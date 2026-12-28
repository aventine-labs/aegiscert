// @doc_ref: DOC-103 (docs/living_apps/DOC_103_aegis_core.md) | @work_order: AL-DEV-323
// ==============================================================================
// AEGIS CORE (libaegis_sys): RFC 8785 JCS CANONICALIZER, ED25519 RECEIPTS &
// PILLAR 1 128-BYTE CRYPTOGRAPHIC AUDIT STREAM
// File: packages/aegis-core/include/aegis_sys_jcs_receipt.hpp
//
// Provides:
//   1. Strict RFC 8259 JSON parser and RFC 8785 JCS canonical serializer with
//      100% byte-for-byte parity against scripts/generate_audit_receipt.js.
//   2. OpenSSL EVP_PKEY_ED25519 receipt key management (0600 PKCS#8 PEM),
//      SPKI hex extraction, signing, and constant-time signature verification.
//   3. Pillar 1 ImmutableAuditFrame128 (64-byte cacheline aligned, 128 bytes)
//      and AuditChainLog with automatic torn-tail crash recovery and full
//      genesis-to-tip SHA-256 hash-chain verification.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGIS_CORE_SYS_JCS_RECEIPT_HPP
#define AEGIS_CORE_SYS_JCS_RECEIPT_HPP

#include "aegis_crypto_sha256.hpp"
#include "aegis_durable_io_lock.hpp"
#include "aegis_json_minimal.hpp"
#include "aegis_sys_atomic_fs.hpp"

#include <openssl/bio.h>
#include <openssl/crypto.h>
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <openssl/x509.h>

#include <algorithm>
#include <cerrno>
#include <charconv>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <filesystem>
#include <memory>
#include <pwd.h>
#include <string>
#include <string_view>
#include <sys/stat.h>
#include <sys/types.h>
#include <time.h>
#include <type_traits>
#include <unistd.h>
#include <utility>
#include <vector>
#if defined(__APPLE__)
#include <xlocale.h>
#endif

namespace aegis::sys {

namespace fs = std::filesystem;

inline constexpr std::string_view kEd25519SpkiPrefixHex = "302a300506032b6570032100";

inline constexpr uint8_t kEd25519SpkiPrefixBytes[12] = {
    0x30u, 0x2au, 0x30u, 0x05u, 0x06u, 0x03u,
    0x2bu, 0x65u, 0x70u, 0x03u, 0x21u, 0x00u
};

inline constexpr uint64_t kAuditFrameMagicU64 = 0x4145474155443132ULL; // "AEGAUD12"

inline bool is_receipt_seal_root_key(std::string_view key) noexcept {
    return key == "sha256_hash" ||
           key == "cryptographic_seal_sha256" ||
           key == "ed25519_signature_hex" ||
           key == "public_key_spki_hex";
}

namespace detail_jcs {

inline uint64_t realtime_ns_now() noexcept {
    struct timespec ts {};
    if (::clock_gettime(CLOCK_REALTIME, &ts) != 0) {
        return 0ULL;
    }
    return static_cast<uint64_t>(ts.tv_sec) * 1000000000ULL +
           static_cast<uint64_t>(ts.tv_nsec);
}

inline std::string bytes_to_hex_lower(const uint8_t* data, size_t len) {
    static constexpr char kHex[] = "0123456789abcdef";
    std::string out(len * 2u, '0');
    for (size_t i = 0; i < len; ++i) {
        out[i * 2u]     = kHex[(data[i] >> 4) & 0x0Fu];
        out[i * 2u + 1] = kHex[data[i] & 0x0Fu];
    }
    return out;
}

inline int hex_nibble(char c) noexcept {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

inline bool hex_to_bytes_strict(std::string_view hex, uint8_t* out, size_t expectedBytes) noexcept {
    if (hex.size() != expectedBytes * 2u) {
        return false;
    }
    for (size_t i = 0; i < expectedBytes; ++i) {
        const int hi = hex_nibble(hex[i * 2u]);
        const int lo = hex_nibble(hex[i * 2u + 1]);
        if (hi < 0 || lo < 0) {
            return false;
        }
        out[i] = static_cast<uint8_t>((hi << 4) | lo);
    }
    return true;
}

inline std::string trim_ascii_ws(std::string_view s) {
    size_t b = 0;
    while (b < s.size() && (s[b] == ' ' || s[b] == '\t' || s[b] == '\r' || s[b] == '\n')) {
        ++b;
    }
    size_t e = s.size();
    while (e > b && (s[e - 1] == ' ' || s[e - 1] == '\t' || s[e - 1] == '\r' || s[e - 1] == '\n')) {
        --e;
    }
    return std::string(s.substr(b, e - b));
}

// Decode next UTF-8 code point and emit 1 or 2 UTF-16 code units for RFC 8785 Section 3.2.3 key ordering.
inline bool next_utf8_codepoint(std::string_view s, size_t& pos, uint32_t& cpOut) noexcept {
    if (pos >= s.size()) return false;
    const uint8_t b0 = static_cast<uint8_t>(s[pos++]);
    if (b0 < 0x80u) {
        cpOut = b0;
        return true;
    }
    if ((b0 & 0xE0u) == 0xC0u && pos < s.size()) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos++]);
        cpOut = ((static_cast<uint32_t>(b0 & 0x1Fu) << 6) | static_cast<uint32_t>(b1 & 0x3Fu));
        return true;
    }
    if ((b0 & 0xF0u) == 0xE0u && pos + 1 < s.size()) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos++]);
        const uint8_t b2 = static_cast<uint8_t>(s[pos++]);
        cpOut = ((static_cast<uint32_t>(b0 & 0x0Fu) << 12) |
                 (static_cast<uint32_t>(b1 & 0x3Fu) << 6) |
                 static_cast<uint32_t>(b2 & 0x3Fu));
        return true;
    }
    if ((b0 & 0xF8u) == 0xF0u && pos + 2 < s.size()) {
        const uint8_t b1 = static_cast<uint8_t>(s[pos++]);
        const uint8_t b2 = static_cast<uint8_t>(s[pos++]);
        const uint8_t b3 = static_cast<uint8_t>(s[pos++]);
        cpOut = ((static_cast<uint32_t>(b0 & 0x07u) << 18) |
                 (static_cast<uint32_t>(b1 & 0x3Fu) << 12) |
                 (static_cast<uint32_t>(b2 & 0x3Fu) << 6) |
                 static_cast<uint32_t>(b3 & 0x3Fu));
        return true;
    }
    cpOut = b0;
    return true;
}

// RFC 8785 Section 3.2.3 & V8 Array.prototype.sort: UTF-16 code unit lexicographical order.
inline bool jcs_utf16_key_less(std::string_view a, std::string_view b) noexcept {
    size_t pa = 0;
    size_t pb = 0;
    uint16_t pendA = 0;
    uint16_t pendB = 0;
    bool hasPendA = false;
    bool hasPendB = false;

    auto nextUnitA = [&]() noexcept -> int32_t {
        if (hasPendA) {
            hasPendA = false;
            return static_cast<int32_t>(pendA);
        }
        uint32_t cp = 0;
        if (!next_utf8_codepoint(a, pa, cp)) return -1;
        if (cp <= 0xFFFFu) return static_cast<int32_t>(cp);
        cp -= 0x10000u;
        pendA = static_cast<uint16_t>(0xDC00u | (cp & 0x3FFu));
        hasPendA = true;
        return static_cast<int32_t>(0xD800u | ((cp >> 10) & 0x3FFu));
    };

    auto nextUnitB = [&]() noexcept -> int32_t {
        if (hasPendB) {
            hasPendB = false;
            return static_cast<int32_t>(pendB);
        }
        uint32_t cp = 0;
        if (!next_utf8_codepoint(b, pb, cp)) return -1;
        if (cp <= 0xFFFFu) return static_cast<int32_t>(cp);
        cp -= 0x10000u;
        pendB = static_cast<uint16_t>(0xDC00u | (cp & 0x3FFu));
        hasPendB = true;
        return static_cast<int32_t>(0xD800u | ((cp >> 10) & 0x3FFu));
    };

    while (true) {
        const int32_t ua = nextUnitA();
        const int32_t ub = nextUnitB();
        if (ua != ub) {
            return ua < ub;
        }
        if (ua < 0) {
            return false;
        }
    }
}

// RFC 8785 Section 3.2.2.3 / ECMA-262 Number::toString IEEE-754 double serializer.
inline std::string format_jcs_double(double dv) {
    if (!std::isfinite(dv) || dv == 0.0) {
        return "0";
    }
    std::string out;
    if (std::signbit(dv)) {
        out.push_back('-');
        dv = -dv;
    }

    char sciBuf[64];
    const auto tcRes = std::to_chars(sciBuf, sciBuf + sizeof(sciBuf), dv, std::chars_format::scientific);
    if (tcRes.ec != std::errc{}) {
        return "0";
    }
    const std::string_view sci(sciBuf, static_cast<size_t>(tcRes.ptr - sciBuf));
    const size_t ePos = sci.find('e');
    if (ePos == std::string_view::npos) {
        out.append(sci);
        return out;
    }

    std::string digits;
    digits.reserve(20);
    for (size_t i = 0; i < ePos; ++i) {
        if (sci[i] != '.') {
            digits.push_back(sci[i]);
        }
    }
    while (digits.size() > 1 && digits.back() == '0') {
        digits.pop_back();
    }

    int exp10 = 0;
    const std::string_view expPart = sci.substr(ePos + 1);
    const size_t expStart = (!expPart.empty() && expPart[0] == '+') ? 1u : 0u;
    (void)std::from_chars(expPart.data() + expStart, expPart.data() + expPart.size(), exp10);

    const int k = static_cast<int>(digits.size());
    const int n = exp10 + 1;

    if (k <= n && n <= 21) {
        out += digits;
        out.append(static_cast<size_t>(n - k), '0');
    } else if (0 < n && n < k) {
        out.append(digits, 0, static_cast<size_t>(n));
        out.push_back('.');
        out.append(digits, static_cast<size_t>(n), static_cast<size_t>(k - n));
    } else if (-5 <= n && n <= 0) {
        out += "0.";
        out.append(static_cast<size_t>(-n), '0');
        out += digits;
    } else {
        out.push_back(digits[0]);
        if (k > 1) {
            out.push_back('.');
            out.append(digits, 1, static_cast<size_t>(k - 1));
        }
        out.push_back('e');
        out.push_back((exp10 >= 0) ? '+' : '-');
        out += std::to_string(std::abs(exp10));
    }
    return out;
}

} // namespace detail_jcs

struct JsonMember;

struct JsonValue {
    enum class Type : uint8_t { Null, Bool, Int, Double, Str, Arr, Obj };

    Type type = Type::Null;
    bool boolVal = false;
    int64_t intVal = 0;
    double doubleVal = 0.0;
    std::string strVal;
    std::vector<JsonValue> arrVal;
    std::vector<JsonMember> objVal;

    JsonValue();
    JsonValue(const JsonValue&);
    JsonValue(JsonValue&&) noexcept;
    JsonValue& operator=(const JsonValue&);
    JsonValue& operator=(JsonValue&&) noexcept;
    ~JsonValue();

    static JsonValue make_null();
    static JsonValue make_bool(bool b);
    static JsonValue make_int(int64_t i);
    static JsonValue make_double(double d);
    static JsonValue make_str(std::string s);
    static JsonValue make_arr();
    static JsonValue make_obj();

    void set_key(std::string key, JsonValue val);
    const JsonValue* find(std::string_view key) const noexcept;
    std::string get_str(std::string_view key, std::string fallback = "") const;
    void serialize_jcs_into(std::string& out, bool excludeRootReceiptSealKeys = false, bool isRoot = true) const;
    std::string serialize_jcs(bool excludeRootReceiptSealKeys = false) const;
    void serialize_pretty_into(std::string& out, int indent = 0) const;
    std::string serialize_pretty() const;
};

struct JsonMember {
    std::string first;
    JsonValue second;
};

inline JsonValue::JsonValue() = default;
inline JsonValue::JsonValue(const JsonValue&) = default;
inline JsonValue::JsonValue(JsonValue&&) noexcept = default;
inline JsonValue& JsonValue::operator=(const JsonValue&) = default;
inline JsonValue& JsonValue::operator=(JsonValue&&) noexcept = default;
inline JsonValue::~JsonValue() = default;

inline JsonValue JsonValue::make_null() { return JsonValue{}; }
inline JsonValue JsonValue::make_bool(bool b) { JsonValue v; v.type = Type::Bool; v.boolVal = b; return v; }
inline JsonValue JsonValue::make_int(int64_t i) { JsonValue v; v.type = Type::Int; v.intVal = i; return v; }
inline JsonValue JsonValue::make_double(double d) {
    if (d == 0.0) return make_int(0);
    if (std::isfinite(d) && std::floor(d) == d &&
        d >= -9007199254740991.0 && d <= 9007199254740991.0) {
        return make_int(static_cast<int64_t>(d));
    }
    JsonValue v;
    v.type = Type::Double;
    v.doubleVal = d;
    return v;
}
inline JsonValue JsonValue::make_str(std::string s) { JsonValue v; v.type = Type::Str; v.strVal = std::move(s); return v; }
inline JsonValue JsonValue::make_arr() { JsonValue v; v.type = Type::Arr; return v; }
inline JsonValue JsonValue::make_obj() { JsonValue v; v.type = Type::Obj; return v; }

inline void JsonValue::set_key(std::string key, JsonValue val) {
    if (type != Type::Obj) {
        type = Type::Obj;
        objVal.clear();
    }
    for (auto& kv : objVal) {
        if (kv.first == key) {
            kv.second = std::move(val);
            return;
        }
    }
    objVal.push_back(JsonMember{std::move(key), std::move(val)});
}

inline const JsonValue* JsonValue::find(std::string_view key) const noexcept {
    if (type != Type::Obj) return nullptr;
    for (const auto& kv : objVal) {
        if (kv.first == key) return &kv.second;
    }
    return nullptr;
}

inline std::string JsonValue::get_str(std::string_view key, std::string fallback) const {
    const JsonValue* p = find(key);
    return (p != nullptr && p->type == Type::Str) ? p->strVal : fallback;
}

inline void JsonValue::serialize_jcs_into(std::string& out, bool excludeRootReceiptSealKeys, bool isRoot) const {
    switch (type) {
        case Type::Null:
            out += "null";
            break;
        case Type::Bool:
            out += (boolVal ? "true" : "false");
            break;
        case Type::Int:
            out += std::to_string(intVal);
            break;
        case Type::Double:
            out += detail_jcs::format_jcs_double(doubleVal);
            break;
        case Type::Str:
            out.push_back('"');
            out += aegis::json::escape(strVal);
            out.push_back('"');
            break;
        case Type::Arr:
            out.push_back('[');
            for (size_t i = 0; i < arrVal.size(); ++i) {
                if (i > 0) out.push_back(',');
                arrVal[i].serialize_jcs_into(out, false, false);
            }
            out.push_back(']');
            break;
        case Type::Obj: {
            std::vector<size_t> indices;
            indices.reserve(objVal.size());
            for (size_t i = 0; i < objVal.size(); ++i) {
                if (isRoot && excludeRootReceiptSealKeys && is_receipt_seal_root_key(objVal[i].first)) {
                    continue;
                }
                indices.push_back(i);
            }
            std::sort(indices.begin(), indices.end(), [&](size_t ia, size_t ib) {
                return detail_jcs::jcs_utf16_key_less(objVal[ia].first, objVal[ib].first);
            });
            out.push_back('{');
            for (size_t k = 0; k < indices.size(); ++k) {
                if (k > 0) out.push_back(',');
                const auto& kv = objVal[indices[k]];
                out.push_back('"');
                out += aegis::json::escape(kv.first);
                out += "\":";
                kv.second.serialize_jcs_into(out, false, false);
            }
            out.push_back('}');
            break;
        }
    }
}

inline std::string JsonValue::serialize_jcs(bool excludeRootReceiptSealKeys) const {
    std::string out;
    out.reserve(256);
    serialize_jcs_into(out, excludeRootReceiptSealKeys, true);
    return out;
}

inline void JsonValue::serialize_pretty_into(std::string& out, int indent) const {
    const std::string pad(static_cast<size_t>(indent), ' ');
    const std::string innerPad(static_cast<size_t>(indent + 2), ' ');
    switch (type) {
        case Type::Null:
            out += "null";
            break;
        case Type::Bool:
            out += (boolVal ? "true" : "false");
            break;
        case Type::Int:
            out += std::to_string(intVal);
            break;
        case Type::Double:
            out += detail_jcs::format_jcs_double(doubleVal);
            break;
        case Type::Str:
            out.push_back('"');
            out += aegis::json::escape(strVal);
            out.push_back('"');
            break;
        case Type::Arr:
            if (arrVal.empty()) {
                out += "[]";
            } else {
                out += "[\n";
                for (size_t i = 0; i < arrVal.size(); ++i) {
                    out += innerPad;
                    arrVal[i].serialize_pretty_into(out, indent + 2);
                    if (i + 1 < arrVal.size()) out.push_back(',');
                    out.push_back('\n');
                }
                out += pad + "]";
            }
            break;
        case Type::Obj:
            if (objVal.empty()) {
                out += "{}";
            } else {
                out += "{\n";
                for (size_t i = 0; i < objVal.size(); ++i) {
                    out += innerPad;
                    out.push_back('"');
                    out += aegis::json::escape(objVal[i].first);
                    out += "\": ";
                    objVal[i].second.serialize_pretty_into(out, indent + 2);
                    if (i + 1 < objVal.size()) out.push_back(',');
                    out.push_back('\n');
                }
                out += pad + "}";
            }
            break;
    }
}

inline std::string JsonValue::serialize_pretty() const {
    std::string out;
    out.reserve(512);
    serialize_pretty_into(out, 0);
    return out;
}

namespace detail_jcs {

class StrictJsonParser {
public:
    explicit StrictJsonParser(std::string_view src) noexcept : src_(src) {}

    bool parse_root(JsonValue& out, std::string* errOut) {
        skip_ws();
        if (pos_ >= src_.size()) {
            detail::set_err(errOut, "Empty JSON input");
            return false;
        }
        if (!parse_value(out, 0u, errOut)) {
            return false;
        }
        skip_ws();
        if (pos_ != src_.size()) {
            detail::set_err(errOut, "Unexpected trailing tokens at byte offset " + std::to_string(pos_));
            return false;
        }
        return true;
    }

private:
    static constexpr unsigned int kMaxDepth = 512u;
    std::string_view src_;
    size_t pos_ = 0;

    void skip_ws() noexcept {
        while (pos_ < src_.size()) {
            const unsigned char c = static_cast<unsigned char>(src_[pos_]);
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
                ++pos_;
            } else {
                break;
            }
        }
    }

    static void append_utf8_cp(std::string& out, uint32_t cp) {
        if (cp <= 0x7Fu) {
            out.push_back(static_cast<char>(cp));
        } else if (cp <= 0x7FFu) {
            out.push_back(static_cast<char>(0xC0u | ((cp >> 6) & 0x1Fu)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        } else if (cp <= 0xFFFFu) {
            out.push_back(static_cast<char>(0xE0u | ((cp >> 12) & 0x0Fu)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        } else {
            out.push_back(static_cast<char>(0xF0u | ((cp >> 18) & 0x07u)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 12) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | ((cp >> 6) & 0x3Fu)));
            out.push_back(static_cast<char>(0x80u | (cp & 0x3Fu)));
        }
    }

    bool parse_hex4(uint32_t& outCp) noexcept {
        if (pos_ + 4 > src_.size()) return false;
        uint32_t val = 0;
        for (int i = 0; i < 4; ++i) {
            const int nib = hex_nibble(src_[pos_++]);
            if (nib < 0) return false;
            val = (val << 4) | static_cast<uint32_t>(nib);
        }
        outCp = val;
        return true;
    }

    bool parse_string(std::string& out, std::string* errOut) {
        if (pos_ >= src_.size() || src_[pos_] != '"') {
            detail::set_err(errOut, "Expected '\"' at byte offset " + std::to_string(pos_));
            return false;
        }
        ++pos_;
        out.clear();
        while (pos_ < src_.size()) {
            const unsigned char uc = static_cast<unsigned char>(src_[pos_++]);
            if (uc == '"') {
                return true;
            }
            if (uc < 0x20u) {
                detail::set_err(errOut, "Unescaped control character in JSON string");
                return false;
            }
            if (uc == '\\') {
                if (pos_ >= src_.size()) {
                    detail::set_err(errOut, "Untruncated escape sequence in JSON string");
                    return false;
                }
                const char esc = src_[pos_++];
                switch (esc) {
                    case '"':  out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/':  out.push_back('/'); break;
                    case 'b':  out.push_back('\b'); break;
                    case 'f':  out.push_back('\f'); break;
                    case 'n':  out.push_back('\n'); break;
                    case 'r':  out.push_back('\r'); break;
                    case 't':  out.push_back('\t'); break;
                    case 'u': {
                        uint32_t cp = 0;
                        if (!parse_hex4(cp)) {
                            detail::set_err(errOut, "Invalid \\uXXXX escape in JSON string");
                            return false;
                        }
                        if (cp >= 0xD800u && cp <= 0xDBFFu) {
                            if (pos_ + 6 > src_.size() || src_[pos_] != '\\' || src_[pos_ + 1] != 'u') {
                                detail::set_err(errOut, "Unpaired high UTF-16 surrogate in JSON string");
                                return false;
                            }
                            pos_ += 2;
                            uint32_t low = 0;
                            if (!parse_hex4(low) || low < 0xDC00u || low > 0xDFFFu) {
                                detail::set_err(errOut, "Invalid low UTF-16 surrogate in JSON string");
                                return false;
                            }
                            cp = 0x10000u + (((cp - 0xD800u) << 10) | (low - 0xDC00u));
                        } else if (cp >= 0xDC00u && cp <= 0xDFFFu) {
                            detail::set_err(errOut, "Unpaired low UTF-16 surrogate in JSON string");
                            return false;
                        }
                        append_utf8_cp(out, cp);
                        break;
                    }
                    default:
                        detail::set_err(errOut, "Invalid escape character in JSON string");
                        return false;
                }
            } else {
                out.push_back(static_cast<char>(uc));
            }
        }
        detail::set_err(errOut, "Unterminated JSON string literal");
        return false;
    }

    bool parse_number(JsonValue& out, std::string* errOut) {
        const size_t start = pos_;
        if (pos_ < src_.size() && src_[pos_] == '-') {
            ++pos_;
        }
        if (pos_ >= src_.size()) {
            detail::set_err(errOut, "Malformed JSON number");
            return false;
        }
        if (src_[pos_] == '0') {
            ++pos_;
            if (pos_ < src_.size() && src_[pos_] >= '0' && src_[pos_] <= '9') {
                detail::set_err(errOut, "Leading zeroes forbidden in JSON number");
                return false;
            }
        } else if (src_[pos_] >= '1' && src_[pos_] <= '9') {
            while (pos_ < src_.size() && src_[pos_] >= '0' && src_[pos_] <= '9') {
                ++pos_;
            }
        } else {
            detail::set_err(errOut, "Invalid digit in JSON number");
            return false;
        }

        bool isFloat = false;
        if (pos_ < src_.size() && src_[pos_] == '.') {
            isFloat = true;
            ++pos_;
            if (pos_ >= src_.size() || src_[pos_] < '0' || src_[pos_] > '9') {
                detail::set_err(errOut, "Expected digit after decimal point in JSON number");
                return false;
            }
            while (pos_ < src_.size() && src_[pos_] >= '0' && src_[pos_] <= '9') {
                ++pos_;
            }
        }

        if (pos_ < src_.size() && (src_[pos_] == 'e' || src_[pos_] == 'E')) {
            isFloat = true;
            ++pos_;
            if (pos_ < src_.size() && (src_[pos_] == '+' || src_[pos_] == '-')) {
                ++pos_;
            }
            if (pos_ >= src_.size() || src_[pos_] < '0' || src_[pos_] > '9') {
                detail::set_err(errOut, "Expected exponent digits in JSON number");
                return false;
            }
            while (pos_ < src_.size() && src_[pos_] >= '0' && src_[pos_] <= '9') {
                ++pos_;
            }
        }

        const std::string_view token = src_.substr(start, pos_ - start);
        if (!isFloat) {
            if (token == "-0") {
                out = JsonValue::make_int(0);
                return true;
            }
            int64_t iv = 0;
            const auto res = std::from_chars(token.data(), token.data() + token.size(), iv);
            if (res.ec == std::errc{} && res.ptr == token.data() + token.size()) {
                out = JsonValue::make_int(iv);
                return true;
            }
        }

        double dv = 0.0;
#if defined(__APPLE__)
        std::string numBuf(token);
        static locale_t cLocale = ::newlocale(LC_NUMERIC_MASK, "C", nullptr);
        char* endPtr = nullptr;
        errno = 0;
        dv = (cLocale != nullptr) ? ::strtod_l(numBuf.c_str(), &endPtr, cLocale)
                                  : std::strtod(numBuf.c_str(), &endPtr);
        if (errno == ERANGE || endPtr != numBuf.c_str() + numBuf.size() || !std::isfinite(dv)) {
            detail::set_err(errOut, "JSON number out of IEEE-754 double range");
            return false;
        }
#else
        const auto dres = std::from_chars(token.data(), token.data() + token.size(), dv);
        if (dres.ec != std::errc{} || dres.ptr != token.data() + token.size() || !std::isfinite(dv)) {
            detail::set_err(errOut, "JSON number out of IEEE-754 double range");
            return false;
        }
#endif
        out = JsonValue::make_double(dv);
        return true;
    }

    bool parse_value(JsonValue& out, unsigned int depth, std::string* errOut) {
        if (depth > kMaxDepth) {
            detail::set_err(errOut, "JSON nesting exceeds maximum depth");
            return false;
        }
        skip_ws();
        if (pos_ >= src_.size()) {
            detail::set_err(errOut, "Unexpected end of JSON input");
            return false;
        }

        const char c = src_[pos_];
        if (c == '"') {
            std::string s;
            if (!parse_string(s, errOut)) return false;
            out = JsonValue::make_str(std::move(s));
            return true;
        }
        if (c == '{') {
            ++pos_;
            out = JsonValue::make_obj();
            skip_ws();
            if (pos_ < src_.size() && src_[pos_] == '}') {
                ++pos_;
                return true;
            }
            while (pos_ < src_.size()) {
                skip_ws();
                std::string key;
                if (!parse_string(key, errOut)) return false;
                skip_ws();
                if (pos_ >= src_.size() || src_[pos_] != ':') {
                    detail::set_err(errOut, "Expected ':' after object key in JSON");
                    return false;
                }
                ++pos_;
                JsonValue val;
                if (!parse_value(val, depth + 1u, errOut)) return false;
                out.set_key(std::move(key), std::move(val));
                skip_ws();
                if (pos_ < src_.size() && src_[pos_] == ',') {
                    ++pos_;
                    continue;
                }
                if (pos_ < src_.size() && src_[pos_] == '}') {
                    ++pos_;
                    return true;
                }
                detail::set_err(errOut, "Expected ',' or '}' in JSON object");
                return false;
            }
            detail::set_err(errOut, "Unterminated JSON object");
            return false;
        }
        if (c == '[') {
            ++pos_;
            out = JsonValue::make_arr();
            skip_ws();
            if (pos_ < src_.size() && src_[pos_] == ']') {
                ++pos_;
                return true;
            }
            while (pos_ < src_.size()) {
                JsonValue elem;
                if (!parse_value(elem, depth + 1u, errOut)) return false;
                out.arrVal.push_back(std::move(elem));
                skip_ws();
                if (pos_ < src_.size() && src_[pos_] == ',') {
                    ++pos_;
                    continue;
                }
                if (pos_ < src_.size() && src_[pos_] == ']') {
                    ++pos_;
                    return true;
                }
                detail::set_err(errOut, "Expected ',' or ']' in JSON array");
                return false;
            }
            detail::set_err(errOut, "Unterminated JSON array");
            return false;
        }
        if (src_.substr(pos_, 4) == "true") {
            pos_ += 4;
            out = JsonValue::make_bool(true);
            return true;
        }
        if (src_.substr(pos_, 5) == "false") {
            pos_ += 5;
            out = JsonValue::make_bool(false);
            return true;
        }
        if (src_.substr(pos_, 4) == "null") {
            pos_ += 4;
            out = JsonValue::make_null();
            return true;
        }
        if (c == '-' || (c >= '0' && c <= '9')) {
            return parse_number(out, errOut);
        }

        detail::set_err(errOut, "Unexpected character in JSON at offset " + std::to_string(pos_));
        return false;
    }
};

} // namespace detail_jcs

inline bool parse_json_strict(std::string_view rawJson, JsonValue& out, std::string* errOut = nullptr) {
    if (rawJson.size() >= 3 &&
        static_cast<unsigned char>(rawJson[0]) == 0xEFu &&
        static_cast<unsigned char>(rawJson[1]) == 0xBBu &&
        static_cast<unsigned char>(rawJson[2]) == 0xBFu) {
        rawJson.remove_prefix(3);
    }
    detail_jcs::StrictJsonParser parser(rawJson);
    return parser.parse_root(out, errOut);
}

inline std::string canonicalize_json_jcs(
    std::string_view rawJson,
    std::string* errOut = nullptr,
    bool excludeRootReceiptSealKeys = false
) {
    JsonValue root;
    if (!parse_json_strict(rawJson, root, errOut)) {
        return {};
    }
    return root.serialize_jcs(excludeRootReceiptSealKeys);
}

inline std::string canonicalize_receipt_json_jcs(
    std::string_view rawReceiptJson,
    std::string* errOut = nullptr
) {
    JsonValue root;
    if (!parse_json_strict(rawReceiptJson, root, errOut)) {
        return {};
    }
    if (root.type != JsonValue::Type::Obj) {
        detail::set_err(errOut, "Audit receipt root must be a JSON object");
        return {};
    }
    return root.serialize_jcs(true);
}

inline bool constant_time_hex_equals(std::string_view hexA, std::string_view hexB) noexcept {
    if (hexA.empty() || hexA.size() != hexB.size() || (hexA.size() % 2u) != 0u) {
        return false;
    }
    const size_t byteLen = hexA.size() / 2u;
    std::vector<uint8_t> bufA(byteLen, 0u);
    std::vector<uint8_t> bufB(byteLen, 0u);
    if (!detail_jcs::hex_to_bytes_strict(hexA, bufA.data(), byteLen) ||
        !detail_jcs::hex_to_bytes_strict(hexB, bufB.data(), byteLen)) {
        return false;
    }
    return ::CRYPTO_memcmp(bufA.data(), bufB.data(), byteLen) == 0;
}

inline std::string extract_ed25519_spki_hex(EVP_PKEY* pkey, std::string* errOut = nullptr) {
    if (pkey == nullptr || ::EVP_PKEY_base_id(pkey) != EVP_PKEY_ED25519) {
        detail::set_err(errOut, "EVP_PKEY is null or not EVP_PKEY_ED25519");
        return {};
    }
    unsigned char* der = nullptr;
    const int derLen = ::i2d_PUBKEY(pkey, &der);
    if (derLen != 44 || der == nullptr) {
        if (der != nullptr) ::OPENSSL_free(der);
        ::ERR_clear_error();
        detail::set_err(errOut, "Unexpected SPKI DER length for Ed25519 public key");
        return {};
    }
    const bool prefixOk = (::CRYPTO_memcmp(der, kEd25519SpkiPrefixBytes, sizeof(kEd25519SpkiPrefixBytes)) == 0);
    std::string spkiHex = prefixOk ? detail_jcs::bytes_to_hex_lower(der, 44u) : std::string{};
    ::OPENSSL_free(der);
    if (!prefixOk) {
        detail::set_err(errOut, "Ed25519 SPKI DER header mismatch");
    }
    return spkiHex;
}

inline std::string sign_ed25519_message_hex(
    EVP_PKEY* pkey,
    std::string_view message,
    std::string* errOut = nullptr
) {
    if (pkey == nullptr || ::EVP_PKEY_base_id(pkey) != EVP_PKEY_ED25519) {
        detail::set_err(errOut, "Invalid Ed25519 signing key");
        return {};
    }
    EVP_MD_CTX* mctx = ::EVP_MD_CTX_new();
    if (mctx == nullptr) {
        detail::set_err(errOut, "EVP_MD_CTX_new failed");
        return {};
    }
    uint8_t sig[64] {};
    size_t sigLen = sizeof(sig);
    const unsigned char* msgPtr = message.empty()
        ? reinterpret_cast<const unsigned char*>("")
        : reinterpret_cast<const unsigned char*>(message.data());

    const bool ok =
        (::EVP_DigestSignInit(mctx, nullptr, nullptr, nullptr, pkey) == 1) &&
        (::EVP_DigestSign(mctx, sig, &sigLen, msgPtr, message.size()) == 1) &&
        (sigLen == 64u);
    ::EVP_MD_CTX_free(mctx);

    if (!ok) {
        ::ERR_clear_error();
        detail::set_err(errOut, "EVP_DigestSign failed for Ed25519");
        return {};
    }
    return detail_jcs::bytes_to_hex_lower(sig, sizeof(sig));
}

struct Ed25519ReceiptKey {
    bool ok = false;
    std::string error;
    fs::path keyPath;
    std::string public_key_spki_hex;
    std::shared_ptr<EVP_PKEY> pkey;

    explicit operator bool() const noexcept {
        return ok && pkey != nullptr && !public_key_spki_hex.empty();
    }

    std::string sign_hex(std::string_view canonicalJcsBytes, std::string* errOut = nullptr) const {
        if (!(*this)) {
            detail::set_err(errOut, "Ed25519ReceiptKey is not initialized");
            return {};
        }
        return sign_ed25519_message_hex(pkey.get(), canonicalJcsBytes, errOut);
    }
};

inline fs::path resolve_default_ed25519_receipt_pem_path() {
    const char* homeEnv = std::getenv("HOME");
    if (homeEnv != nullptr && *homeEnv != '\0') {
        return fs::path(homeEnv) / ".config" / "aegis" / "receipt_ed25519.pem";
    }
    struct passwd pw {};
    struct passwd* pwRes = nullptr;
    char buf[4096];
    if (::getpwuid_r(::geteuid(), &pw, buf, sizeof(buf), &pwRes) == 0 &&
        pwRes != nullptr && pw.pw_dir != nullptr && *pw.pw_dir != '\0') {
        return fs::path(pw.pw_dir) / ".config" / "aegis" / "receipt_ed25519.pem";
    }
    return fs::path("/tmp") / ".config" / "aegis" / "receipt_ed25519.pem";
}

namespace detail_jcs {

inline std::shared_ptr<EVP_PKEY> parse_ed25519_private_pem(std::string_view pemText, std::string* errOut) {
    if (pemText.empty()) {
        detail::set_err(errOut, "Empty PEM key buffer");
        return nullptr;
    }
    BIO* bio = ::BIO_new_mem_buf(pemText.data(), static_cast<int>(pemText.size()));
    if (bio == nullptr) {
        detail::set_err(errOut, "BIO_new_mem_buf failed");
        return nullptr;
    }
    EVP_PKEY* raw = ::PEM_read_bio_PrivateKey(bio, nullptr, nullptr, nullptr);
    ::BIO_free(bio);
    if (raw == nullptr) {
        ::ERR_clear_error();
        detail::set_err(errOut, "PEM_read_bio_PrivateKey failed");
        return nullptr;
    }
    if (::EVP_PKEY_base_id(raw) != EVP_PKEY_ED25519) {
        ::EVP_PKEY_free(raw);
        detail::set_err(errOut, "PEM private key is not EVP_PKEY_ED25519");
        return nullptr;
    }
    return std::shared_ptr<EVP_PKEY>(raw, ::EVP_PKEY_free);
}

} // namespace detail_jcs

inline Ed25519ReceiptKey load_or_create_ed25519_receipt_pem(
    const fs::path& pemPath = {},
    std::string* errOut = nullptr
) {
    Ed25519ReceiptKey res{};

    auto finalizeFromPkey = [&](std::shared_ptr<EVP_PKEY> pk, const fs::path& resolvedPath) -> Ed25519ReceiptKey {
        std::string spkiErr;
        std::string spkiHex = extract_ed25519_spki_hex(pk.get(), &spkiErr);
        if (spkiHex.empty()) {
            res.error = spkiErr;
            detail::set_err(errOut, res.error);
            return res;
        }
        res.ok = true;
        res.keyPath = resolvedPath;
        res.public_key_spki_hex = std::move(spkiHex);
        res.pkey = std::move(pk);
        return res;
    };

    if (pemPath.empty()) {
        const char* envVal = std::getenv("AEGIS_RECEIPT_SIGNING_KEY_PEM");
        if (envVal != nullptr && *envVal != '\0') {
            const std::string trimmed = detail_jcs::trim_ascii_ws(envVal);
            if (!trimmed.empty()) {
                std::string pemContent;
                fs::path srcPath;
                if (trimmed.rfind("-----BEGIN", 0) == 0) {
                    pemContent.reserve(trimmed.size());
                    for (size_t i = 0; i < trimmed.size(); ++i) {
                        if (trimmed[i] == '\\' && i + 1 < trimmed.size() && trimmed[i + 1] == 'n') {
                            pemContent.push_back('\n');
                            ++i;
                        } else {
                            pemContent.push_back(trimmed[i]);
                        }
                    }
                } else {
                    srcPath = fs::path(trimmed);
                    if (!read_file_bounded_nofollow(srcPath, 64 * 1024, pemContent, &res.error)) {
                        detail::set_err(errOut, res.error);
                        return res;
                    }
                }
                auto pk = detail_jcs::parse_ed25519_private_pem(pemContent, &res.error);
                if (!pemContent.empty()) {
                    ::OPENSSL_cleanse(pemContent.data(), pemContent.size());
                }
                if (!pk) {
                    detail::set_err(errOut, res.error);
                    return res;
                }
                return finalizeFromPkey(std::move(pk), srcPath);
            }
        }
    }

    const fs::path targetPath = pemPath.empty() ? resolve_default_ed25519_receipt_pem_path() : pemPath;
    struct stat st {};
    errno = 0;
    if (::lstat(targetPath.c_str(), &st) == 0) {
        if (S_ISLNK(st.st_mode) || !S_ISREG(st.st_mode)) {
            res.error = "Refusing symlink or non-regular Ed25519 PEM file: " + targetPath.string();
            detail::set_err(errOut, res.error);
            return res;
        }
        (void)::chmod(targetPath.c_str(), static_cast<mode_t>(0600));
        std::string pemContent;
        if (!read_file_bounded_nofollow(targetPath, 64 * 1024, pemContent, &res.error)) {
            detail::set_err(errOut, res.error);
            return res;
        }
        auto pk = detail_jcs::parse_ed25519_private_pem(pemContent, &res.error);
        if (!pemContent.empty()) {
            ::OPENSSL_cleanse(pemContent.data(), pemContent.size());
        }
        if (!pk) {
            detail::set_err(errOut, res.error);
            return res;
        }
        return finalizeFromPkey(std::move(pk), targetPath);
    }

    // Generate new Ed25519 keypair via OpenSSL EVP_PKEY_ED25519 and persist with 0600 permissions.
    EVP_PKEY_CTX* kctx = ::EVP_PKEY_CTX_new_id(EVP_PKEY_ED25519, nullptr);
    if (kctx == nullptr) {
        ::ERR_clear_error();
        res.error = "EVP_PKEY_CTX_new_id(EVP_PKEY_ED25519) failed";
        detail::set_err(errOut, res.error);
        return res;
    }
    EVP_PKEY* rawPkey = nullptr;
    const bool genOk = (::EVP_PKEY_keygen_init(kctx) == 1) && (::EVP_PKEY_keygen(kctx, &rawPkey) == 1);
    ::EVP_PKEY_CTX_free(kctx);
    if (!genOk || rawPkey == nullptr) {
        if (rawPkey != nullptr) ::EVP_PKEY_free(rawPkey);
        ::ERR_clear_error();
        res.error = "EVP_PKEY_keygen failed for EVP_PKEY_ED25519";
        detail::set_err(errOut, res.error);
        return res;
    }
    std::shared_ptr<EVP_PKEY> pk(rawPkey, ::EVP_PKEY_free);

    BIO* memBio = ::BIO_new(::BIO_s_mem());
    if (memBio == nullptr) {
        res.error = "BIO_new(BIO_s_mem) failed";
        detail::set_err(errOut, res.error);
        return res;
    }
    const int wrotePem = ::PEM_write_bio_PKCS8PrivateKey(
        memBio, pk.get(), nullptr, nullptr, 0, nullptr, nullptr
    );
    if (wrotePem != 1) {
        ::BIO_free(memBio);
        ::ERR_clear_error();
        res.error = "PEM_write_bio_PKCS8PrivateKey failed";
        detail::set_err(errOut, res.error);
        return res;
    }

    char* bioData = nullptr;
    const long bioLen = ::BIO_get_mem_data(memBio, &bioData);
    if (bioLen <= 0 || bioData == nullptr) {
        ::BIO_free(memBio);
        res.error = "Empty PKCS#8 PEM output from OpenSSL";
        detail::set_err(errOut, res.error);
        return res;
    }

    std::string pemText(bioData, static_cast<size_t>(bioLen));
    ::OPENSSL_cleanse(bioData, static_cast<size_t>(bioLen));
    ::BIO_free(memBio);

    const bool saved = atomic_write_file_0600(targetPath, pemText, &res.error);
    ::OPENSSL_cleanse(pemText.data(), pemText.size());
    if (!saved) {
        detail::set_err(errOut, res.error);
        return res;
    }

    return finalizeFromPkey(std::move(pk), targetPath);
}

inline bool verify_ed25519_spki_hex(
    std::string_view spkiHex,
    std::string_view message,
    std::string_view sigHex
) {
    uint8_t spkiDer[44] {};
    uint8_t sigBytes[64] {};
    if (!detail_jcs::hex_to_bytes_strict(spkiHex, spkiDer, sizeof(spkiDer)) ||
        !detail_jcs::hex_to_bytes_strict(sigHex, sigBytes, sizeof(sigBytes))) {
        return false;
    }
    if (::CRYPTO_memcmp(spkiDer, kEd25519SpkiPrefixBytes, sizeof(kEd25519SpkiPrefixBytes)) != 0) {
        return false;
    }

    const unsigned char* derPtr = spkiDer;
    EVP_PKEY* pubKey = ::d2i_PUBKEY(nullptr, &derPtr, static_cast<long>(sizeof(spkiDer)));
    if (pubKey == nullptr) {
        ::ERR_clear_error();
        return false;
    }
    if (::EVP_PKEY_base_id(pubKey) != EVP_PKEY_ED25519) {
        ::EVP_PKEY_free(pubKey);
        return false;
    }

    EVP_MD_CTX* mctx = ::EVP_MD_CTX_new();
    if (mctx == nullptr) {
        ::EVP_PKEY_free(pubKey);
        return false;
    }

    const unsigned char* msgPtr = message.empty()
        ? reinterpret_cast<const unsigned char*>("")
        : reinterpret_cast<const unsigned char*>(message.data());

    const bool verified =
        (::EVP_DigestVerifyInit(mctx, nullptr, nullptr, nullptr, pubKey) == 1) &&
        (::EVP_DigestVerify(mctx, sigBytes, sizeof(sigBytes), msgPtr, message.size()) == 1);

    ::EVP_MD_CTX_free(mctx);
    ::EVP_PKEY_free(pubKey);
    if (!verified) {
        ::ERR_clear_error();
    }
    return verified;
}

inline bool seal_and_sign_receipt_object(
    JsonValue& receiptObj,
    const Ed25519ReceiptKey& key,
    std::string* errOut = nullptr
) {
    if (receiptObj.type != JsonValue::Type::Obj) {
        detail::set_err(errOut, "Receipt must be a JSON object");
        return false;
    }
    if (!key) {
        detail::set_err(errOut, "Invalid Ed25519ReceiptKey for signing");
        return false;
    }
    const std::string canonicalJson = receiptObj.serialize_jcs(true);
    const std::string digestHex = aegis::crypto::sha256_str_hex(canonicalJson);
    const std::string sigHex = key.sign_hex(canonicalJson, errOut);
    if (sigHex.empty()) {
        return false;
    }
    receiptObj.set_key("cryptographic_seal_sha256", JsonValue::make_str(digestHex));
    receiptObj.set_key("sha256_hash", JsonValue::make_str(digestHex));
    receiptObj.set_key("public_key_spki_hex", JsonValue::make_str(key.public_key_spki_hex));
    receiptObj.set_key("ed25519_signature_hex", JsonValue::make_str(sigHex));
    return true;
}

inline bool verify_audit_receipt_json(
    std::string_view rawReceiptJson,
    std::string* errOut = nullptr
) {
    JsonValue receipt;
    if (!parse_json_strict(rawReceiptJson, receipt, errOut) || receipt.type != JsonValue::Type::Obj) {
        detail::set_err(errOut, "Malformed audit receipt JSON object");
        return false;
    }
    const std::string verdict = receipt.get_str("verdict");
    if (verdict != "PASS") {
        detail::set_err(errOut, "Receipt verdict is not PASS: " + verdict);
        return false;
    }

    const std::string canonicalJson = receipt.serialize_jcs(true);
    const std::string expectedHash = aegis::crypto::sha256_str_hex(canonicalJson);

    const std::string sha256Field = receipt.get_str("sha256_hash");
    const std::string sealField = receipt.get_str("cryptographic_seal_sha256");
    if (sha256Field.empty() && sealField.empty()) {
        detail::set_err(errOut, "Receipt missing SHA-256 cryptographic seal");
        return false;
    }
    if (!sha256Field.empty() && !constant_time_hex_equals(sha256Field, expectedHash)) {
        detail::set_err(errOut, "Receipt sha256_hash mismatch");
        return false;
    }
    if (!sealField.empty() && !constant_time_hex_equals(sealField, expectedHash)) {
        detail::set_err(errOut, "Receipt cryptographic_seal_sha256 mismatch");
        return false;
    }

    const std::string spkiHex = receipt.get_str("public_key_spki_hex");
    const std::string sigHex = receipt.get_str("ed25519_signature_hex");
    const std::string schemaVer = receipt.get_str("schema_version");
    // AL-DEV-856 (P0-B1): Always require Ed25519 signature; forbid schema downgrade below 1.3.0!
    if (schemaVer != "1.3.0") {
        detail::set_err(errOut, "Receipt schema_version must be 1.3.0 (schema downgrade rejected: " + schemaVer + ")");
        return false;
    }
    if (spkiHex.empty() || sigHex.empty()) {
        detail::set_err(errOut, "Receipt missing required Ed25519 signature or SPKI key");
        return false;
    }
    if (!verify_ed25519_spki_hex(spkiHex, canonicalJson, sigHex)) {
        detail::set_err(errOut, "Ed25519 signature verification failed");
        return false;
    }
    return true;
}

// ==============================================================================
// Pillar 1: 128-Byte Cryptographic Audit Stream (ImmutableAuditFrame128)
// ==============================================================================

struct alignas(64) ImmutableAuditFrame128 {
    uint64_t magic_u64;
    uint64_t seq_u64;
    uint64_t timestamp_ns_u64;
    uint32_t domain_id_u32;
    uint32_t op_code_u32;
    int64_t  status_i64;
    uint8_t  prev_chain_sha256[32];
    uint8_t  payload_sha256[32];
    uint8_t  frame_mac_trunc24[24];
};

static_assert(sizeof(ImmutableAuditFrame128) == 128, "ImmutableAuditFrame128 must be exactly 128 bytes");
static_assert(alignof(ImmutableAuditFrame128) == 64, "ImmutableAuditFrame128 must be 64-byte cacheline aligned");
static_assert(std::is_standard_layout_v<ImmutableAuditFrame128>, "ImmutableAuditFrame128 must have standard layout");
static_assert(offsetof(ImmutableAuditFrame128, magic_u64) == 0);
static_assert(offsetof(ImmutableAuditFrame128, seq_u64) == 8);
static_assert(offsetof(ImmutableAuditFrame128, timestamp_ns_u64) == 16);
static_assert(offsetof(ImmutableAuditFrame128, domain_id_u32) == 24);
static_assert(offsetof(ImmutableAuditFrame128, op_code_u32) == 28);
static_assert(offsetof(ImmutableAuditFrame128, status_i64) == 32);
static_assert(offsetof(ImmutableAuditFrame128, prev_chain_sha256) == 40);
static_assert(offsetof(ImmutableAuditFrame128, payload_sha256) == 72);
static_assert(offsetof(ImmutableAuditFrame128, frame_mac_trunc24) == 104);

inline void compute_audit_frame_seal24(const ImmutableAuditFrame128& frame, uint8_t out24[24]) noexcept {
    uint8_t digest[32];
    aegis::crypto::sha256_bytes(reinterpret_cast<const uint8_t*>(&frame), 104u, digest);
    std::memcpy(out24, digest, 24u);
}

inline bool verify_audit_frame_seal24(const ImmutableAuditFrame128& frame) noexcept {
    if (frame.magic_u64 != kAuditFrameMagicU64) {
        return false;
    }
    uint8_t expected24[24];
    compute_audit_frame_seal24(frame, expected24);
    return ::CRYPTO_memcmp(frame.frame_mac_trunc24, expected24, 24u) == 0;
}

class AuditChainLog {
public:
    explicit AuditChainLog(fs::path logPath)
        : logPath_(std::move(logPath)),
          lockPath_(logPath_.string() + ".lock") {}

    const fs::path& path() const noexcept { return logPath_; }
    const fs::path& lock_path() const noexcept { return lockPath_; }

    bool recover_torn_tail(size_t* truncatedBytesOut = nullptr, std::string* errOut = nullptr) {
        if (truncatedBytesOut != nullptr) {
            *truncatedBytesOut = 0;
        }
        ScopedFileLock guard(lockPath_, true, false, errOut);
        if (!guard) {
            return false;
        }
        int fd = open_log_rw_0600(errOut);
        if (fd < 0) {
            return false;
        }
        off_t alignedSize = 0;
        const bool ok = truncate_torn_tail_locked_fd(fd, alignedSize, truncatedBytesOut, errOut);
        (void)::close(fd);
        return ok;
    }

    bool append(
        uint32_t domainId,
        uint32_t opCode,
        int64_t status,
        const uint8_t payloadSha256[32],
        ImmutableAuditFrame128* frameOut = nullptr,
        std::string* errOut = nullptr
    ) {
        if (payloadSha256 == nullptr) {
            detail::set_err(errOut, "AuditChainLog::append requires non-null payloadSha256[32]");
            return false;
        }

        ScopedFileLock guard(lockPath_, true, false, errOut);
        if (!guard) {
            return false;
        }

        const int fd = open_log_rw_0600(errOut);
        if (fd < 0) {
            return false;
        }

        off_t alignedSize = 0;
        if (!truncate_torn_tail_locked_fd(fd, alignedSize, nullptr, errOut)) {
            (void)::close(fd);
            return false;
        }

        const uint64_t nextSeq = static_cast<uint64_t>(alignedSize / 128);
        uint8_t prevChainHash[32] {};
        if (nextSeq > 0) {
            ImmutableAuditFrame128 prevFrame {};
            if (!aegis::io::pread_all_retry(fd, &prevFrame, sizeof(prevFrame), alignedSize - 128)) {
                (void)::close(fd);
                detail::set_err(errOut, "Failed reading previous frame in AuditChainLog");
                return false;
            }
            if (prevFrame.seq_u64 != nextSeq - 1ULL || !verify_audit_frame_seal24(prevFrame)) {
                (void)::close(fd);
                detail::set_err(errOut, "Refusing to append onto corrupted AuditChainLog tip frame");
                return false;
            }
            aegis::crypto::sha256_bytes(
                reinterpret_cast<const uint8_t*>(&prevFrame),
                sizeof(prevFrame),
                prevChainHash
            );
        }

        ImmutableAuditFrame128 frame {};
        std::memset(&frame, 0, sizeof(frame));
        frame.magic_u64 = kAuditFrameMagicU64;
        frame.seq_u64 = nextSeq;
        frame.timestamp_ns_u64 = detail_jcs::realtime_ns_now();
        frame.domain_id_u32 = domainId;
        frame.op_code_u32 = opCode;
        frame.status_i64 = status;
        std::memcpy(frame.prev_chain_sha256, prevChainHash, 32u);
        std::memcpy(frame.payload_sha256, payloadSha256, 32u);
        compute_audit_frame_seal24(frame, frame.frame_mac_trunc24);

        if (!aegis::io::pwrite_all_retry(fd, &frame, sizeof(frame), alignedSize)) {
            const int werr = errno;
            (void)::close(fd);
            detail::set_err(errOut, detail::errno_msg("Failed writing frame to AuditChainLog", werr));
            return false;
        }

        if (!detail::fdatasync_retry(fd)) {
            const int derr = errno;
            (void)::close(fd);
            detail::set_err(errOut, detail::errno_msg("fdatasync failed on AuditChainLog", derr));
            return false;
        }

        (void)::close(fd);
        if (frameOut != nullptr) {
            *frameOut = frame;
        }
        return true;
    }

    bool append_payload(
        uint32_t domainId,
        uint32_t opCode,
        int64_t status,
        std::string_view payloadBytes,
        ImmutableAuditFrame128* frameOut = nullptr,
        std::string* errOut = nullptr
    ) {
        uint8_t payloadDigest[32];
        aegis::crypto::sha256_bytes(
            reinterpret_cast<const uint8_t*>(payloadBytes.data()),
            payloadBytes.size(),
            payloadDigest
        );
        return append(domainId, opCode, status, payloadDigest, frameOut, errOut);
    }

    bool verify_chain(uint64_t* verifiedFramesOut = nullptr, std::string* errOut = nullptr) const {
        if (verifiedFramesOut != nullptr) {
            *verifiedFramesOut = 0;
        }
        if (logPath_.empty()) {
            detail::set_err(errOut, "AuditChainLog path is empty");
            return false;
        }

        errno = 0;
        const int fd = ::open(logPath_.c_str(), O_RDONLY | O_NOFOLLOW | O_CLOEXEC);
        if (fd < 0) {
            detail::set_err(errOut, detail::errno_msg("Failed opening AuditChainLog for verification", errno));
            return false;
        }

        struct stat st {};
        if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0) {
            (void)::close(fd);
            detail::set_err(errOut, "AuditChainLog is not a valid regular file");
            return false;
        }

        if ((st.st_size % 128) != 0) {
            (void)::close(fd);
            detail::set_err(
                errOut,
                "AuditChainLog size (" + std::to_string(static_cast<long long>(st.st_size)) +
                ") is not a multiple of 128 bytes (unrecovered torn tail)"
            );
            return false;
        }

        const uint64_t totalFrames = static_cast<uint64_t>(st.st_size / 128);
        uint8_t expectedPrevChain[32] {};

        for (uint64_t seq = 0; seq < totalFrames; ++seq) {
            ImmutableAuditFrame128 frame {};
            const off_t off = static_cast<off_t>(seq * 128ULL);
            if (!aegis::io::pread_all_retry(fd, &frame, sizeof(frame), off)) {
                (void)::close(fd);
                detail::set_err(errOut, "Short read at frame " + std::to_string(seq));
                return false;
            }
            if (frame.magic_u64 != kAuditFrameMagicU64) {
                (void)::close(fd);
                detail::set_err(errOut, "Invalid magic_u64 at frame " + std::to_string(seq));
                return false;
            }
            if (frame.seq_u64 != seq) {
                (void)::close(fd);
                detail::set_err(
                    errOut,
                    "Sequence mismatch at frame index " + std::to_string(seq) +
                    " (got " + std::to_string(frame.seq_u64) + ")"
                );
                return false;
            }
            if (::CRYPTO_memcmp(frame.prev_chain_sha256, expectedPrevChain, 32u) != 0) {
                (void)::close(fd);
                detail::set_err(errOut, "prev_chain_sha256 broken at frame " + std::to_string(seq));
                return false;
            }
            if (!verify_audit_frame_seal24(frame)) {
                (void)::close(fd);
                detail::set_err(errOut, "frame_mac_trunc24 seal mismatch at frame " + std::to_string(seq));
                return false;
            }
            aegis::crypto::sha256_bytes(
                reinterpret_cast<const uint8_t*>(&frame),
                sizeof(frame),
                expectedPrevChain
            );
        }

        (void)::close(fd);
        if (verifiedFramesOut != nullptr) {
            *verifiedFramesOut = totalFrames;
        }
        return true;
    }

    uint64_t frame_count() const noexcept {
        struct stat st {};
        if (::lstat(logPath_.c_str(), &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0) {
            return 0ULL;
        }
        return static_cast<uint64_t>(st.st_size / 128);
    }

private:
    fs::path logPath_;
    fs::path lockPath_;

    int open_log_rw_0600(std::string* errOut) const {
        if (logPath_.empty() || logPath_.filename().empty()) {
            detail::set_err(errOut, "AuditChainLog requires a non-empty file path");
            return -1;
        }
        if (!detail::ensure_parent_dir_exists(logPath_, errOut)) {
            return -1;
        }
        errno = 0;
        const int fd = ::open(
            logPath_.c_str(),
            O_RDWR | O_CREAT | O_NOFOLLOW | O_CLOEXEC,
            static_cast<mode_t>(0600)
        );
        if (fd < 0) {
            detail::set_err(errOut, detail::errno_msg("Failed opening AuditChainLog " + logPath_.string(), errno));
            return -1;
        }
        struct stat st {};
        if (::fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
            (void)::close(fd);
            detail::set_err(errOut, "AuditChainLog target is not a regular file: " + logPath_.string());
            return -1;
        }
        if ((st.st_mode & static_cast<mode_t>(0777)) != static_cast<mode_t>(0600)) {
            if (::fchmod(fd, static_cast<mode_t>(0600)) != 0) {
                const int cerr = errno;
                (void)::close(fd);
                detail::set_err(errOut, detail::errno_msg("fchmod(0600) failed on AuditChainLog", cerr));
                return -1;
            }
        }
        return fd;
    }

    static bool truncate_torn_tail_locked_fd(
        int fd,
        off_t& alignedSizeOut,
        size_t* truncatedBytesOut,
        std::string* errOut
    ) {
        struct stat st {};
        errno = 0;
        if (::fstat(fd, &st) != 0 || st.st_size < 0) {
            detail::set_err(errOut, detail::errno_msg("fstat failed on AuditChainLog", errno));
            return false;
        }
        const off_t rem = st.st_size % 128;
        alignedSizeOut = st.st_size - rem;
        if (rem != 0) {
            while (true) {
                errno = 0;
                if (::ftruncate(fd, alignedSizeOut) == 0) {
                    break;
                }
                if (errno == EINTR) {
                    continue;
                }
                detail::set_err(errOut, detail::errno_msg("ftruncate failed during torn-tail recovery", errno));
                return false;
            }
            if (!detail::fdatasync_retry(fd)) {
                detail::set_err(errOut, detail::errno_msg("fdatasync failed during torn-tail recovery", errno));
                return false;
            }
            if (truncatedBytesOut != nullptr) {
                *truncatedBytesOut = static_cast<size_t>(rem);
            }
        }
        return true;
    }
};

} // namespace aegis::sys

#endif // AEGIS_CORE_SYS_JCS_RECEIPT_HPP
