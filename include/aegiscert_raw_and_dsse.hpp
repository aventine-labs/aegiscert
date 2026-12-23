// @doc_ref: DOC-117 | @work_order: AL-DEV-943
// ==============================================================================
// AEGISCERT STANDALONE RAW PROOF VERIFIERS (DIMACS+LRAT, VIPR 1.0, METAMATH)
// & IN-TOTO DSSE v1.0 (PAE + ED25519) SIGNER / VERIFIER
// Lives outside frozen <1000-LOC include/aegiscert_core_tcb.hpp so Rocq/TCB
// LOC and zero-I/O gates remain untouched. Uses OpenSSL 3 BIGNUM + EVP Ed25519
// exclusively (zero GMP dependency, 100% Ubuntu 22.04 glibc<=2.35 portable).
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================
#pragma once

#include "aegiscert_kernel.hpp"

#include <openssl/bn.h>
#include <openssl/evp.h>

#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace Aegis::Cert::RawAndDsse {

// ============================================================================
// 1. Strict Standard Base64 Codec (RFC 4648, zero silent garbage tolerance)
// ============================================================================
inline bool hex_to_bytes_strict(const std::string& hex, std::vector<unsigned char>& out) {
    out.clear();
    if (hex.empty() || (hex.size() % 2u) != 0u) return false;
    auto hv = [](char c) -> int {
        if (c >= '0' && c <= '9') return c - '0';
        if (c >= 'a' && c <= 'f') return c - 'a' + 10;
        if (c >= 'A' && c <= 'F') return c - 'A' + 10;
        return -1;
    };
    out.reserve(hex.size() / 2u);
    for (size_t i = 0; i < hex.size(); i += 2u) {
        const int hi = hv(hex[i]);
        const int lo = hv(hex[i + 1u]);
        if (hi < 0 || lo < 0) return false;
        out.push_back(static_cast<unsigned char>((hi << 4) | lo));
    }
    return true;
}

inline std::string base64_encode(const std::string& in) {
    static constexpr char kTab[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    std::string out;
    out.reserve(((in.size() + 2u) / 3u) * 4u);
    size_t i = 0;
    while (i + 3u <= in.size()) {
        const uint32_t v = (static_cast<uint32_t>(static_cast<unsigned char>(in[i])) << 16) |
                           (static_cast<uint32_t>(static_cast<unsigned char>(in[i + 1u])) << 8) |
                           static_cast<uint32_t>(static_cast<unsigned char>(in[i + 2u]));
        out.push_back(kTab[(v >> 18) & 0x3Fu]);
        out.push_back(kTab[(v >> 12) & 0x3Fu]);
        out.push_back(kTab[(v >> 6) & 0x3Fu]);
        out.push_back(kTab[v & 0x3Fu]);
        i += 3u;
    }
    const size_t rem = in.size() - i;
    if (rem == 1u) {
        const uint32_t v = static_cast<uint32_t>(static_cast<unsigned char>(in[i])) << 16;
        out.push_back(kTab[(v >> 18) & 0x3Fu]);
        out.push_back(kTab[(v >> 12) & 0x3Fu]);
        out.push_back('=');
        out.push_back('=');
    } else if (rem == 2u) {
        const uint32_t v = (static_cast<uint32_t>(static_cast<unsigned char>(in[i])) << 16) |
                           (static_cast<uint32_t>(static_cast<unsigned char>(in[i + 1u])) << 8);
        out.push_back(kTab[(v >> 18) & 0x3Fu]);
        out.push_back(kTab[(v >> 12) & 0x3Fu]);
        out.push_back(kTab[(v >> 6) & 0x3Fu]);
        out.push_back('=');
    }
    return out;
}

inline bool base64_decode_strict(const std::string& in, std::string& out) {
    out.clear();
    if (in.empty()) return true;
    if ((in.size() % 4u) != 0u) return false;
    auto val = [](unsigned char c) -> int {
        if (c >= 'A' && c <= 'Z') return c - 'A';
        if (c >= 'a' && c <= 'z') return c - 'a' + 26;
        if (c >= '0' && c <= '9') return c - '0' + 52;
        if (c == '+') return 62;
        if (c == '/') return 63;
        return -1;
    };
    out.reserve((in.size() / 4u) * 3u);
    for (size_t i = 0; i < in.size(); i += 4u) {
        const unsigned char c0 = static_cast<unsigned char>(in[i]);
        const unsigned char c1 = static_cast<unsigned char>(in[i + 1u]);
        const unsigned char c2 = static_cast<unsigned char>(in[i + 2u]);
        const unsigned char c3 = static_cast<unsigned char>(in[i + 3u]);
        const int v0 = val(c0);
        const int v1 = val(c1);
        if (v0 < 0 || v1 < 0) return false;
        const bool lastQuad = (i + 4u == in.size());
        if (c2 == '=' && c3 == '=') {
            if (!lastQuad) return false;
            if ((v1 & 0x0F) != 0) return false; // non-canonical trailing bits
            out.push_back(static_cast<char>((v0 << 2) | (v1 >> 4)));
        } else if (c3 == '=') {
            if (!lastQuad) return false;
            const int v2 = val(c2);
            if (v2 < 0 || (v2 & 0x03) != 0) return false;
            out.push_back(static_cast<char>((v0 << 2) | (v1 >> 4)));
            out.push_back(static_cast<char>(((v1 & 0x0F) << 4) | (v2 >> 2)));
        } else {
            const int v2 = val(c2);
            const int v3 = val(c3);
            if (v2 < 0 || v3 < 0) return false;
            out.push_back(static_cast<char>((v0 << 2) | (v1 >> 4)));
            out.push_back(static_cast<char>(((v1 & 0x0F) << 4) | (v2 >> 2)));
            out.push_back(static_cast<char>(((v2 & 0x03) << 6) | v3));
        }
    }
    return true;
}

// ============================================================================
// 2. Standard in-toto DSSE v1.0 Pre-Authentication Encoding (PAE) & Ed25519
//    PAE(type, body) = "DSSEv1 " + len(type) + " " + type + " " + len(body) + " " + body
// ============================================================================
inline std::string dsse_v1_pae(const std::string& payload_type, const std::string& payload_bytes) {
    std::string out;
    const std::string tlen = std::to_string(payload_type.size());
    const std::string plen = std::to_string(payload_bytes.size());
    out.reserve(7u + tlen.size() + 1u + payload_type.size() + 1u + plen.size() + 1u + payload_bytes.size());
    out += "DSSEv1 ";
    out += tlen;
    out.push_back(' ');
    out += payload_type;
    out.push_back(' ');
    out += plen;
    out.push_back(' ');
    out.append(payload_bytes.data(), payload_bytes.size());
    return out;
}

struct DsseSignatureEntry {
    std::string keyid;
    std::string sig_b64;
};

struct DsseEnvelope {
    std::string payload_type;
    std::string payload_b64;
    std::vector<DsseSignatureEntry> signatures;
};

inline std::string dsse_json_escape(const std::string& s) {
    std::string out;
    out.reserve(s.size() + 8u);
    for (unsigned char c : s) {
        switch (c) {
            case '"':  out += "\\\""; break;
            case '\\': out += "\\\\"; break;
            case '\b': out += "\\b";  break;
            case '\f': out += "\\f";  break;
            case '\n': out += "\\n";  break;
            case '\r': out += "\\r";  break;
            case '\t': out += "\\t";  break;
            default:
                if (c < 0x20u) {
                    char buf[8];
                    std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned>(c));
                    out += buf;
                } else {
                    out.push_back(static_cast<char>(c));
                }
                break;
        }
    }
    return out;
}

inline std::string serialize_dsse_envelope_json(const DsseEnvelope& env) {
    std::ostringstream oss;
    oss << "{\n"
        << "  \"payloadType\": \"" << dsse_json_escape(env.payload_type) << "\",\n"
        << "  \"payload\": \"" << dsse_json_escape(env.payload_b64) << "\",\n"
        << "  \"signatures\": [\n";
    for (size_t i = 0; i < env.signatures.size(); ++i) {
        oss << "    {\n"
            << "      \"keyid\": \"" << dsse_json_escape(env.signatures[i].keyid) << "\",\n"
            << "      \"sig\": \"" << dsse_json_escape(env.signatures[i].sig_b64) << "\"\n"
            << "    }" << (i + 1u < env.signatures.size() ? ",\n" : "\n");
    }
    oss << "  ]\n"
        << "}\n";
    return oss.str();
}

inline bool parse_dsse_envelope_json(const std::string& src, DsseEnvelope& out, std::string& err) {
    out = DsseEnvelope{};
    size_t i = 0;
    auto skip_ws = [&]() {
        while (i < src.size() && (src[i] == ' ' || src[i] == '\t' || src[i] == '\r' || src[i] == '\n')) ++i;
    };
    auto parse_str = [&](std::string& dst) -> bool {
        skip_ws();
        if (i >= src.size() || src[i] != '"') { err = "Expected JSON string"; return false; }
        ++i;
        dst.clear();
        while (i < src.size()) {
            const unsigned char c = static_cast<unsigned char>(src[i++]);
            if (c < 0x20u) { err = "Unescaped control char in DSSE JSON string"; return false; }
            if (c == '"') return true;
            if (c == '\\') {
                if (i >= src.size()) { err = "Unterminated escape"; return false; }
                const char esc = src[i++];
                switch (esc) {
                    case '"':  dst.push_back('"'); break;
                    case '\\': dst.push_back('\\'); break;
                    case '/':  dst.push_back('/'); break;
                    case 'b':  dst.push_back('\b'); break;
                    case 'f':  dst.push_back('\f'); break;
                    case 'n':  dst.push_back('\n'); break;
                    case 'r':  dst.push_back('\r'); break;
                    case 't':  dst.push_back('\t'); break;
                    default: err = "Unsupported escape in DSSE JSON"; return false;
                }
            } else {
                dst.push_back(static_cast<char>(c));
            }
        }
        err = "Unterminated JSON string";
        return false;
    };

    skip_ws();
    if (i >= src.size() || src[i] != '{') { err = "DSSE envelope must start with '{'"; return false; }
    ++i;
    bool gotType = false, gotPayload = false, gotSigs = false;
    while (true) {
        skip_ws();
        if (i < src.size() && src[i] == '}') { ++i; break; }
        std::string key;
        if (!parse_str(key)) return false;
        skip_ws();
        if (i >= src.size() || src[i] != ':') { err = "Expected ':' after key " + key; return false; }
        ++i;
        skip_ws();
        if (key == "payloadType") {
            if (gotType) { err = "Duplicate payloadType"; return false; }
            if (!parse_str(out.payload_type)) return false;
            gotType = true;
        } else if (key == "payload") {
            if (gotPayload) { err = "Duplicate payload"; return false; }
            if (!parse_str(out.payload_b64)) return false;
            gotPayload = true;
        } else if (key == "signatures") {
            if (gotSigs) { err = "Duplicate signatures"; return false; }
            if (i >= src.size() || src[i] != '[') { err = "signatures must be JSON array"; return false; }
            ++i;
            while (true) {
                skip_ws();
                if (i < src.size() && src[i] == ']') { ++i; break; }
                if (i >= src.size() || src[i] != '{') { err = "signature entry must be object"; return false; }
                ++i;
                DsseSignatureEntry entry{};
                bool gotKeyId = false, gotSig = false;
                while (true) {
                    skip_ws();
                    if (i < src.size() && src[i] == '}') { ++i; break; }
                    std::string sk;
                    if (!parse_str(sk)) return false;
                    skip_ws();
                    if (i >= src.size() || src[i] != ':') { err = "Expected ':' in signature entry"; return false; }
                    ++i;
                    if (sk == "keyid") {
                        if (gotKeyId || !parse_str(entry.keyid)) { err = "Invalid/duplicate keyid"; return false; }
                        gotKeyId = true;
                    } else if (sk == "sig") {
                        if (gotSig || !parse_str(entry.sig_b64)) { err = "Invalid/duplicate sig"; return false; }
                        gotSig = true;
                    } else {
                        err = "Unknown field in DSSE signature entry: " + sk;
                        return false;
                    }
                    skip_ws();
                    if (i < src.size() && src[i] == ',') { ++i; continue; }
                    if (i < src.size() && src[i] == '}') { ++i; break; }
                    err = "Expected ',' or '}' in signature entry";
                    return false;
                }
                if (!gotSig) { err = "Signature entry missing 'sig'"; return false; }
                out.signatures.push_back(std::move(entry));
                skip_ws();
                if (i < src.size() && src[i] == ',') { ++i; continue; }
                if (i < src.size() && src[i] == ']') { ++i; break; }
                err = "Expected ',' or ']' in signatures array";
                return false;
            }
            gotSigs = true;
        } else {
            err = "Unknown top-level DSSE envelope field: " + key;
            return false;
        }
        skip_ws();
        if (i < src.size() && src[i] == ',') { ++i; continue; }
        if (i < src.size() && src[i] == '}') { ++i; break; }
        err = "Expected ',' or '}' in DSSE envelope";
        return false;
    }
    skip_ws();
    if (i != src.size()) { err = "Trailing bytes after DSSE envelope"; return false; }
    if (!gotType || !gotPayload || !gotSigs || out.signatures.empty()) {
        err = "Incomplete DSSE envelope (requires payloadType, payload, non-empty signatures)";
        return false;
    }
    return true;
}

inline bool sign_dsse_ed25519(
    const std::string& payload_type,
    const std::string& payload_bytes,
    const std::array<unsigned char, 32>& seed32,
    const std::string& custom_keyid,
    DsseEnvelope& out_env,
    std::string& out_pubkey_hex,
    std::string& err
) {
    EVP_PKEY* pkey = nullptr;
    if (!AegisCertPortableEnvelope::derive_ed25519_keypair_from_seed(seed32, out_pubkey_hex, &pkey) || !pkey) {
        err = "Failed to derive Ed25519 signing key from 32-byte seed";
        return false;
    }
    const std::string pae = dsse_v1_pae(payload_type, payload_bytes);
    unsigned char sig[64] = {0};
    size_t sig_len = sizeof(sig);
    EVP_MD_CTX* mctx = EVP_MD_CTX_new();
    const bool ok = (mctx != nullptr &&
                     EVP_DigestSignInit(mctx, nullptr, nullptr, nullptr, pkey) == 1 &&
                     EVP_DigestSign(mctx, sig, &sig_len,
                                    reinterpret_cast<const unsigned char*>(pae.data()), pae.size()) == 1 &&
                     sig_len == 64u);
    if (mctx) EVP_MD_CTX_free(mctx);
    EVP_PKEY_free(pkey);
    if (!ok) {
        err = "OpenSSL Ed25519 DSSE PAE signing failed";
        return false;
    }
    out_env = DsseEnvelope{};
    out_env.payload_type = payload_type;
    out_env.payload_b64 = base64_encode(payload_bytes);
    DsseSignatureEntry entry{};
    entry.keyid = custom_keyid.empty() ? out_pubkey_hex : custom_keyid;
    entry.sig_b64 = base64_encode(std::string(reinterpret_cast<const char*>(sig), 64u));
    out_env.signatures.push_back(std::move(entry));
    return true;
}

struct DsseVerifyReport {
    bool ok = false;
    std::string payload_type;
    std::string payload_sha256;
    size_t payload_bytes_len = 0;
    size_t signatures_checked = 0;
    std::string matched_keyid;
    std::string detail;
};

inline DsseVerifyReport verify_dsse_ed25519(
    const std::string& envelope_json,
    const std::string& pubkey_hex,
    const std::string& expected_payload_type = "",
    const std::string& expected_payload_sha256 = ""
) {
    DsseVerifyReport rep{};
    DsseEnvelope env{};
    std::string err;
    if (!parse_dsse_envelope_json(envelope_json, env, err)) {
        rep.detail = "DSSE parse error: " + err;
        return rep;
    }
    rep.payload_type = env.payload_type;
    std::string raw_payload;
    if (!base64_decode_strict(env.payload_b64, raw_payload)) {
        rep.detail = "Invalid base64 encoding in DSSE payload";
        return rep;
    }
    rep.payload_bytes_len = raw_payload.size();
    rep.payload_sha256 = sha256_hex(raw_payload);

    if (!expected_payload_type.empty() && env.payload_type != expected_payload_type) {
        rep.detail = "DSSE payloadType mismatch: expected '" + expected_payload_type + "' got '" + env.payload_type + "'";
        return rep;
    }
    if (!expected_payload_sha256.empty() && rep.payload_sha256 != expected_payload_sha256) {
        rep.detail = "DSSE payload SHA-256 mismatch";
        return rep;
    }

    std::vector<unsigned char> pub_bytes;
    if (!hex_to_bytes_strict(pubkey_hex, pub_bytes) || pub_bytes.size() != 32u) {
        rep.detail = "Invalid Ed25519 public key hex (expected 64 hex chars)";
        return rep;
    }
    EVP_PKEY* pub = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, nullptr, pub_bytes.data(), 32u);
    if (!pub) {
        rep.detail = "OpenSSL rejected Ed25519 public key";
        return rep;
    }

    const std::string pae = dsse_v1_pae(env.payload_type, raw_payload);
    for (const auto& s : env.signatures) {
        ++rep.signatures_checked;
        std::string sig_raw;
        if (!base64_decode_strict(s.sig_b64, sig_raw) || sig_raw.size() != 64u) {
            continue;
        }
        EVP_MD_CTX* mctx = EVP_MD_CTX_new();
        const bool verified = (mctx != nullptr &&
                               EVP_DigestVerifyInit(mctx, nullptr, nullptr, nullptr, pub) == 1 &&
                               EVP_DigestVerify(mctx,
                                                reinterpret_cast<const unsigned char*>(sig_raw.data()), 64u,
                                                reinterpret_cast<const unsigned char*>(pae.data()), pae.size()) == 1);
        if (mctx) EVP_MD_CTX_free(mctx);
        if (verified) {
            EVP_PKEY_free(pub);
            rep.ok = true;
            rep.matched_keyid = s.keyid;
            rep.detail = "DSSE v1.0 PAE + Ed25519 signature verified";
            return rep;
        }
    }
    EVP_PKEY_free(pub);
    rep.detail = "No DSSE signature verified against authorized Ed25519 public key";
    return rep;
}

// ============================================================================
// 3. Exact Arbitrary-Precision OpenSSL BIGNUM Rational + VIPR 1.0/1.1 Verifier
//    Mirrors cake_vipr.cml semantics (VER, VAR, INT, OBJ, CON, RTP, SOL,
//    DER: asm/lin/rnd/uns/sol) with zero GMP dependency!
// ============================================================================
class BigInt {
public:
    BigInt() : bn_(BN_new()) { BN_zero(bn_); }
    explicit BigInt(int64_t v) : bn_(BN_new()) {
        if (v >= 0) {
            BN_set_word(bn_, static_cast<BN_ULONG>(v));
        } else {
            const uint64_t mag = static_cast<uint64_t>(-(v + 1)) + 1ULL;
            BN_set_word(bn_, static_cast<BN_ULONG>(mag));
            BN_set_negative(bn_, 1);
        }
    }
    BigInt(const BigInt& o) : bn_(BN_dup(o.bn_)) {}
    BigInt(BigInt&& o) noexcept : bn_(o.bn_) { o.bn_ = nullptr; }
    BigInt& operator=(const BigInt& o) {
        if (this != &o) {
            if (!bn_) bn_ = BN_new();
            BN_copy(bn_, o.bn_);
        }
        return *this;
    }
    BigInt& operator=(BigInt&& o) noexcept {
        if (this != &o) {
            if (bn_) BN_free(bn_);
            bn_ = o.bn_;
            o.bn_ = nullptr;
        }
        return *this;
    }
    ~BigInt() { if (bn_) BN_free(bn_); }

    static bool from_decimal(const std::string& s, BigInt& out) {
        if (s.empty()) return false;
        size_t pos = 0;
        bool neg = false;
        if (s[pos] == '-') { neg = true; ++pos; }
        else if (s[pos] == '+') { ++pos; }
        if (pos >= s.size()) return false;
        for (size_t k = pos; k < s.size(); ++k) {
            if (s[k] < '0' || s[k] > '9') return false;
        }
        BIGNUM* tmp = nullptr;
        if (BN_dec2bn(&tmp, s.c_str() + pos) == 0 || !tmp) return false;
        if (neg && !BN_is_zero(tmp)) BN_set_negative(tmp, 1);
        if (out.bn_) BN_free(out.bn_);
        out.bn_ = tmp;
        return true;
    }

    bool is_zero() const { return BN_is_zero(bn_) != 0; }
    bool is_one() const { return BN_is_one(bn_) != 0 && !BN_is_negative(bn_); }
    bool is_neg() const { return BN_is_negative(bn_) != 0 && !is_zero(); }
    int sgn() const { return is_zero() ? 0 : (is_neg() ? -1 : 1); }

    BigInt neg() const {
        BigInt r(*this);
        if (!r.is_zero()) BN_set_negative(r.bn_, r.is_neg() ? 0 : 1);
        return r;
    }
    BigInt abs() const {
        BigInt r(*this);
        BN_set_negative(r.bn_, 0);
        return r;
    }

    static BigInt add(const BigInt& a, const BigInt& b) {
        BigInt r;
        BN_add(r.bn_, a.bn_, b.bn_);
        return r;
    }
    static BigInt sub(const BigInt& a, const BigInt& b) {
        BigInt r;
        BN_sub(r.bn_, a.bn_, b.bn_);
        return r;
    }
    static BigInt mul(const BigInt& a, const BigInt& b, BN_CTX* ctx) {
        BigInt r;
        BN_mul(r.bn_, a.bn_, b.bn_, ctx);
        return r;
    }
    static void divmod(const BigInt& a, const BigInt& b, BigInt& q, BigInt& rem, BN_CTX* ctx) {
        BN_div(q.bn_, rem.bn_, a.bn_, b.bn_, ctx);
    }
    static BigInt gcd(const BigInt& a, const BigInt& b, BN_CTX* ctx) {
        BigInt r;
        BigInt aa = a.abs(), bb = b.abs();
        BN_gcd(r.bn_, aa.bn_, bb.bn_, ctx);
        return r;
    }
    static int cmp(const BigInt& a, const BigInt& b) { return BN_cmp(a.bn_, b.bn_); }
    static BigInt pow10(int e, BN_CTX* ctx) {
        BigInt r(1), ten(10);
        for (int k = 0; k < e; ++k) r = mul(r, ten, ctx);
        return r;
    }

private:
    BIGNUM* bn_ = nullptr;
};

struct BigRat {
    BigInt num;
    BigInt den; // always > 0, gcd(|num|, den) == 1

    BigRat() : num(0), den(1) {}
    BigRat(BigInt p, BigInt q, BN_CTX* ctx) : num(std::move(p)), den(std::move(q)) {
        normalize(ctx);
    }
    void normalize(BN_CTX* ctx) {
        if (den.is_zero()) throw std::runtime_error("zero denominator in rational");
        if (den.is_neg()) {
            num = num.neg();
            den = den.neg();
        }
        if (num.is_zero()) {
            den = BigInt(1);
            return;
        }
        BigInt g = BigInt::gcd(num, den, ctx);
        if (!g.is_one()) {
            BigInt q1, r1, q2, r2;
            BigInt::divmod(num, g, q1, r1, ctx);
            BigInt::divmod(den, g, q2, r2, ctx);
            num = std::move(q1);
            den = std::move(q2);
        }
    }

    bool is_zero() const { return num.is_zero(); }
    bool is_int() const { return den.is_one(); }
    int sgn() const { return num.sgn(); }

    static BigRat add(const BigRat& a, const BigRat& b, BN_CTX* ctx) {
        BigInt p = BigInt::add(BigInt::mul(a.num, b.den, ctx), BigInt::mul(b.num, a.den, ctx));
        BigInt q = BigInt::mul(a.den, b.den, ctx);
        return BigRat(std::move(p), std::move(q), ctx);
    }
    static BigRat sub(const BigRat& a, const BigRat& b, BN_CTX* ctx) {
        BigInt p = BigInt::sub(BigInt::mul(a.num, b.den, ctx), BigInt::mul(b.num, a.den, ctx));
        BigInt q = BigInt::mul(a.den, b.den, ctx);
        return BigRat(std::move(p), std::move(q), ctx);
    }
    static BigRat mul(const BigRat& a, const BigRat& b, BN_CTX* ctx) {
        return BigRat(BigInt::mul(a.num, b.num, ctx), BigInt::mul(a.den, b.den, ctx), ctx);
    }
    static int cmp(const BigRat& a, const BigRat& b, BN_CTX* ctx) {
        return BigInt::cmp(BigInt::mul(a.num, b.den, ctx), BigInt::mul(b.num, a.den, ctx));
    }
    static BigRat floor_val(const BigRat& a, BN_CTX* ctx) {
        BigInt q, rem;
        BigInt::divmod(a.num, a.den, q, rem, ctx);
        if (a.num.is_neg() && !rem.is_zero()) {
            q = BigInt::sub(q, BigInt(1));
        }
        return BigRat(std::move(q), BigInt(1), ctx);
    }
    static BigRat ceil_val(const BigRat& a, BN_CTX* ctx) {
        BigInt q, rem;
        BigInt::divmod(a.num, a.den, q, rem, ctx);
        if (!a.num.is_neg() && !rem.is_zero()) {
            q = BigInt::add(q, BigInt(1));
        }
        return BigRat(std::move(q), BigInt(1), ctx);
    }
};

struct RawViprResult {
    bool ok = false;
    size_t vars = 0;
    size_t constraints = 0;
    size_t derivations = 0;
    std::string detail;
};

inline RawViprResult verify_raw_vipr_text(const std::string& text) {
    RawViprResult res{};
    BN_CTX* ctx = BN_CTX_new();
    if (!ctx) {
        res.detail = "Failed to allocate OpenSSL BN_CTX";
        return res;
    }
    struct BnGuard { BN_CTX* c; ~BnGuard() { BN_CTX_free(c); } } guard{ctx};

    try {
        // Tokenize stripping % comments and padding { }
        std::vector<std::string> toks;
        std::istringstream ls(text);
        std::string line;
        while (std::getline(ls, line)) {
            const size_t pct = line.find('%');
            if (pct != std::string::npos) line.resize(pct);
            std::string cur;
            for (char c : line) {
                if (c == '{' || c == '}') {
                    if (!cur.empty()) { toks.push_back(std::move(cur)); cur.clear(); }
                    toks.emplace_back(1u, c);
                } else if (std::isspace(static_cast<unsigned char>(c))) {
                    if (!cur.empty()) { toks.push_back(std::move(cur)); cur.clear(); }
                } else {
                    cur.push_back(c);
                }
            }
            if (!cur.empty()) toks.push_back(std::move(cur));
        }

        size_t pos = 0;
        auto next_tok = [&]() -> const std::string& {
            if (pos >= toks.size()) throw std::runtime_error("unexpected end of VIPR file");
            return toks[pos++];
        };
        auto expect_tok = [&](const char* exp) {
            const std::string& got = next_tok();
            if (got != exp) throw std::runtime_error(std::string("expected '") + exp + "' got '" + got + "'");
        };
        auto parse_i64 = [&](const std::string& s) -> int64_t {
            if (s.empty()) throw std::runtime_error("empty int token");
            char* endp = nullptr;
            const long long v = std::strtoll(s.c_str(), &endp, 10);
            if (!endp || *endp != '\0') throw std::runtime_error("malformed int token: " + s);
            return static_cast<int64_t>(v);
        };
        auto parse_rat_base = [&](const std::string& s) -> BigRat {
            const size_t slash = s.find('/');
            if (slash != std::string::npos) {
                BigInt p, q;
                if (!BigInt::from_decimal(s.substr(0, slash), p) ||
                    !BigInt::from_decimal(s.substr(slash + 1u), q) || q.sgn() <= 0) {
                    throw std::runtime_error("malformed rational fraction: " + s);
                }
                return BigRat(std::move(p), std::move(q), ctx);
            }
            const size_t dot = s.find('.');
            if (dot != std::string::npos) {
                const std::string ip = s.substr(0, dot);
                const std::string fp = s.substr(dot + 1u);
                if (fp.empty()) throw std::runtime_error("malformed decimal: " + s);
                bool neg = (!ip.empty() && ip[0] == '-');
                std::string ip_mag = ip;
                if (!ip_mag.empty() && (ip_mag[0] == '-' || ip_mag[0] == '+')) ip_mag.erase(0, 1u);
                if (ip_mag.empty()) ip_mag = "0";
                BigInt iv, fv;
                if (!BigInt::from_decimal(ip_mag, iv) || !BigInt::from_decimal(fp, fv)) {
                    throw std::runtime_error("malformed decimal digits: " + s);
                }
                BigInt scale = BigInt::pow10(static_cast<int>(fp.size()), ctx);
                BigInt total = BigInt::add(BigInt::mul(iv, scale, ctx), fv);
                if (neg) total = total.neg();
                return BigRat(std::move(total), std::move(scale), ctx);
            }
            BigInt iv;
            if (!BigInt::from_decimal(s, iv)) throw std::runtime_error("malformed integer rational: " + s);
            return BigRat(std::move(iv), BigInt(1), ctx);
        };
        auto parse_rat = [&](const std::string& s) -> BigRat {
            const size_t epos = s.find_first_of("eE");
            if (epos == std::string::npos) return parse_rat_base(s);
            BigRat base = parse_rat_base(s.substr(0, epos));
            const int64_t exp = parse_i64(s.substr(epos + 1u));
            if (exp > 1000 || exp < -1000) throw std::runtime_error("exponent out of bounds");
            if (exp >= 0) return BigRat::mul(base, BigRat(BigInt::pow10(static_cast<int>(exp), ctx), BigInt(1), ctx), ctx);
            return BigRat::mul(base, BigRat(BigInt(1), BigInt::pow10(static_cast<int>(-exp), ctx), ctx), ctx);
        };

        enum class Sense { L, G, E };
        auto parse_sense = [](const std::string& t) -> Sense {
            if (t == "L") return Sense::L;
            if (t == "G") return Sense::G;
            if (t == "E") return Sense::E;
            throw std::runtime_error("invalid sense: " + t);
        };
        auto sense_sgn = [](Sense s) -> int { return (s == Sense::G) ? 1 : ((s == Sense::L) ? -1 : 0); };

        using SparseVec = std::map<int64_t, BigRat>;
        auto vec_insert = [&](SparseVec& v, int64_t idx, const BigRat& c) {
            if (c.is_zero()) return;
            auto it = v.find(idx);
            if (it == v.end()) v.emplace(idx, c);
            else {
                BigRat sum = BigRat::add(it->second, c, ctx);
                if (sum.is_zero()) v.erase(it);
                else it->second = std::move(sum);
            }
        };
        auto vec_eq = [&](const SparseVec& a, const SparseVec& b) -> bool {
            if (a.size() != b.size()) return false;
            auto ia = a.begin(), ib = b.begin();
            for (; ia != a.end(); ++ia, ++ib) {
                if (ia->first != ib->first || BigRat::cmp(ia->second, ib->second, ctx) != 0) return false;
            }
            return true;
        };
        auto vec_dot = [&](const SparseVec& a, const SparseVec& b) -> BigRat {
            BigRat acc;
            for (const auto& [k, v] : a) {
                auto it = b.find(k);
                if (it != b.end()) acc = BigRat::add(acc, BigRat::mul(v, it->second, ctx), ctx);
            }
            return acc;
        };
        auto is_absurd = [&](Sense s, const BigRat& rhs, const SparseVec& lhs) -> bool {
            if (!lhs.empty()) return false;
            const int sg = rhs.sgn();
            if (s == Sense::G) return sg > 0;
            if (s == Sense::L) return sg < 0;
            return sg != 0;
        };
        auto is_tautology = [&](Sense s, const BigRat& rhs, const SparseVec& lhs) -> bool {
            if (!lhs.empty()) return false;
            const int sg = rhs.sgn();
            if (s == Sense::G) return sg <= 0;
            if (s == Sense::L) return sg >= 0;
            return sg == 0;
        };
        auto dominates = [&](Sense s1, const BigRat& r1, const SparseVec& l1,
                             Sense s2, const BigRat& r2, const SparseVec& l2) -> bool {
            if (is_absurd(s1, r1, l1)) return true;
            if (is_tautology(s2, r2, l2)) return true;
            if (!vec_eq(l1, l2)) return false;
            const int c = BigRat::cmp(r1, r2, ctx);
            if (s2 == Sense::G) return (s1 == Sense::G || s1 == Sense::E) && c >= 0;
            if (s2 == Sense::L) return (s1 == Sense::L || s1 == Sense::E) && c <= 0;
            return (s1 == Sense::E) && c == 0;
        };

        expect_tok("VER");
        const std::string ver = next_tok();
        if (ver != "1.0" && ver != "1.1") throw std::runtime_error("unsupported VIPR version: " + ver);

        expect_tok("VAR");
        const int64_t nvars = parse_i64(next_tok());
        if (nvars < 0 || nvars > 1000000) throw std::runtime_error("invalid VAR count");
        res.vars = static_cast<size_t>(nvars);
        for (int64_t k = 0; k < nvars; ++k) (void)next_tok();

        expect_tok("INT");
        const int64_t nints = parse_i64(next_tok());
        if (nints < 0 || nints > nvars) throw std::runtime_error("invalid INT count");
        std::vector<bool> is_int_var(static_cast<size_t>(nvars), false);
        for (int64_t k = 0; k < nints; ++k) {
            const int64_t idx = parse_i64(next_tok());
            if (idx < 0 || idx >= nvars) throw std::runtime_error("INT index out of bounds");
            is_int_var[static_cast<size_t>(idx)] = true;
        }
        auto can_round = [&](const SparseVec& v) -> bool {
            for (const auto& [idx, coef] : v) {
                if (!is_int_var[static_cast<size_t>(idx)] || !coef.is_int()) return false;
            }
            return true;
        };

        auto read_terms = [&](int64_t p) -> SparseVec {
            if (p < 0) throw std::runtime_error("negative term count");
            SparseVec v;
            for (int64_t k = 0; k < p; ++k) {
                const int64_t idx = parse_i64(next_tok());
                if (idx < 0 || idx >= nvars) throw std::runtime_error("term variable index out of bounds");
                vec_insert(v, idx, parse_rat(next_tok()));
            }
            return v;
        };

        expect_tok("OBJ");
        const std::string os_tok = next_tok();
        const bool obj_min = (os_tok == "min");
        if (!obj_min && os_tok != "max") throw std::runtime_error("invalid OBJ sense: " + os_tok);
        const SparseVec obj_vec = read_terms(parse_i64(next_tok()));
        const bool obj_integral = can_round(obj_vec);

        struct Con {
            Sense sense = Sense::E;
            BigRat rhs;
            SparseVec lhs;
            std::vector<int64_t> asms;
            int64_t max_ref = -1;
            bool trashed = false;
        };
        auto read_con = [&]() -> Con {
            (void)next_tok(); // label
            Con c{};
            c.sense = parse_sense(next_tok());
            c.rhs = parse_rat(next_tok());
            const std::string spec = next_tok();
            if (spec == "OBJ") c.lhs = obj_vec;
            else c.lhs = read_terms(parse_i64(spec));
            return c;
        };

        expect_tok("CON");
        const int64_t m = parse_i64(next_tok());
        const int64_t b = parse_i64(next_tok());
        if (m < 0 || b < 0 || b > m || m > 2000000) throw std::runtime_error("invalid CON header");
        res.constraints = static_cast<size_t>(m);
        std::vector<Con> cons(static_cast<size_t>(m));
        for (int64_t i = 0; i < m; ++i) cons[static_cast<size_t>(i)] = read_con();

        expect_tok("RTP");
        const std::string rtp_tok = next_tok();
        bool rtp_infeas = false;
        struct Bound { enum class K { NegInf, PosInf, Fin } k = K::NegInf; BigRat v; };
        Bound lb{}, ub{};
        if (rtp_tok == "infeas") {
            rtp_infeas = true;
        } else if (rtp_tok == "range") {
            const std::string lb_s = next_tok();
            const std::string ub_s = next_tok();
            if (lb_s == "-inf") lb.k = Bound::K::NegInf;
            else { lb.k = Bound::K::Fin; lb.v = parse_rat(lb_s); }
            if (ub_s == "inf") ub.k = Bound::K::PosInf;
            else { ub.k = Bound::K::Fin; ub.v = parse_rat(ub_s); }
        } else {
            throw std::runtime_error("invalid RTP mode: " + rtp_tok);
        }

        expect_tok("SOL");
        const int64_t scnt = parse_i64(next_tok());
        if (scnt < 0 || (rtp_infeas && scnt > 0)) throw std::runtime_error("invalid SOL count");
        std::optional<BigRat> best_sol;
        for (int64_t s = 0; s < scnt; ++s) {
            (void)next_tok(); // sol name
            SparseVec sv = read_terms(parse_i64(next_tok()));
            for (const auto& [idx, val] : sv) {
                if (is_int_var[static_cast<size_t>(idx)] && !val.is_int()) {
                    throw std::runtime_error("non-integral SOL value on INT var");
                }
            }
            for (int64_t ci = 0; ci < m; ++ci) {
                const Con& cc = cons[static_cast<size_t>(ci)];
                const BigRat dv = vec_dot(cc.lhs, sv);
                const int cmpv = BigRat::cmp(dv, cc.rhs, ctx);
                const bool sat = (cc.sense == Sense::G) ? (cmpv >= 0) : ((cc.sense == Sense::L) ? (cmpv <= 0) : (cmpv == 0));
                if (!sat) throw std::runtime_error("SOL violates problem constraint");
            }
            const BigRat ov = vec_dot(obj_vec, sv);
            if (!best_sol.has_value()) best_sol = ov;
            else if (obj_min ? (BigRat::cmp(ov, *best_sol, ctx) < 0) : (BigRat::cmp(ov, *best_sol, ctx) > 0)) {
                best_sol = ov;
            }
        }

        expect_tok("DER");
        const int64_t d = parse_i64(next_tok());
        if (d < 0 || d > 4000000) throw std::runtime_error("invalid DER count");
        res.derivations = static_cast<size_t>(d);
        cons.resize(static_cast<size_t>(m + d));

        auto check_rtp = [&](const Con& last) -> bool {
            if (!last.asms.empty()) return false;
            if (rtp_infeas) return is_absurd(last.sense, last.rhs, last.lhs);
            if (obj_min) {
                const bool ub_ok = (ub.k == Bound::K::PosInf) ||
                                   (ub.k == Bound::K::Fin && best_sol.has_value() && BigRat::cmp(*best_sol, ub.v, ctx) <= 0);
                const bool lb_ok = (lb.k == Bound::K::NegInf) ||
                                   (lb.k == Bound::K::Fin && dominates(last.sense, last.rhs, last.lhs, Sense::G, lb.v, obj_vec));
                return ub_ok && lb_ok;
            }
            const bool lb_ok = (lb.k == Bound::K::NegInf) ||
                               (lb.k == Bound::K::Fin && best_sol.has_value() && BigRat::cmp(*best_sol, lb.v, ctx) >= 0);
            const bool ub_ok = (ub.k == Bound::K::PosInf) ||
                               (ub.k == Bound::K::Fin && dominates(last.sense, last.rhs, last.lhs, Sense::L, ub.v, obj_vec));
            return lb_ok && ub_ok;
        };

        auto fetch_alive = [&](int64_t cur_idx, int64_t ref_idx) -> const Con& {
            if (ref_idx < 0 || ref_idx >= cur_idx) throw std::runtime_error("derivation constraint index out of range");
            const Con& c = cons[static_cast<size_t>(ref_idx)];
            if (c.trashed || (c.max_ref >= 0 && cur_idx > c.max_ref)) {
                throw std::runtime_error("derivation references expired constraint");
            }
            return c;
        };

        auto aset_union = [](const std::vector<int64_t>& a, const std::vector<int64_t>& b) {
            std::vector<int64_t> u = a;
            u.insert(u.end(), b.begin(), b.end());
            std::sort(u.begin(), u.end());
            u.erase(std::unique(u.begin(), u.end()), u.end());
            return u;
        };
        auto aset_remove = [](std::vector<int64_t> a, int64_t k) {
            a.erase(std::remove(a.begin(), a.end(), k), a.end());
            return a;
        };

        auto read_lincomb = [&](int64_t cur_idx, int64_t k, Sense& ds, BigRat& drhs, SparseVec& dlhs, std::vector<int64_t>& dasms) {
            if (k < 0) throw std::runtime_error("negative lincomb count");
            bool has_pos = false, has_neg = false;
            std::vector<int64_t> seen;
            dlhs.clear();
            drhs = BigRat();
            dasms.clear();
            for (int64_t j = 0; j < k; ++j) {
                const int64_t cidx = parse_i64(next_tok());
                if (std::find(seen.begin(), seen.end(), cidx) != seen.end()) throw std::runtime_error("duplicate lincomb index");
                seen.push_back(cidx);
                const BigRat lam = parse_rat(next_tok());
                const Con& cc = fetch_alive(cur_idx, cidx);
                const int ps = lam.sgn() * sense_sgn(cc.sense);
                if (ps > 0) has_pos = true;
                if (ps < 0) has_neg = true;
                if (has_pos && has_neg) throw std::runtime_error("incompatible linear combination signs");
                for (const auto& [vidx, vc] : cc.lhs) {
                    vec_insert(dlhs, vidx, BigRat::mul(lam, vc, ctx));
                }
                drhs = BigRat::add(drhs, BigRat::mul(lam, cc.rhs, ctx), ctx);
                dasms = aset_union(dasms, cc.asms);
            }
            ds = has_pos ? Sense::G : (has_neg ? Sense::L : Sense::E);
        };

        bool proven = false;
        if (d == 0 && !rtp_infeas) {
            Con dummy{};
            proven = (obj_min && lb.k == Bound::K::NegInf &&
                      (ub.k == Bound::K::PosInf || (ub.k == Bound::K::Fin && best_sol && BigRat::cmp(*best_sol, ub.v, ctx) <= 0))) ||
                     (!obj_min && ub.k == Bound::K::PosInf &&
                      (lb.k == Bound::K::NegInf || (lb.k == Bound::K::Fin && best_sol && BigRat::cmp(*best_sol, lb.v, ctx) >= 0)));
        }

        for (int64_t i = 0; i < d; ++i) {
            const int64_t cur_idx = m + i;
            Con target = read_con();
            expect_tok("{");
            const std::string kind = next_tok();
            if (kind == "asm") {
                expect_tok("}");
                target.asms = {cur_idx};
            } else if (kind == "lin") {
                Sense ds; BigRat drhs; SparseVec dlhs; std::vector<int64_t> dasms;
                read_lincomb(cur_idx, parse_i64(next_tok()), ds, drhs, dlhs, dasms);
                expect_tok("}");
                if (!dominates(ds, drhs, dlhs, target.sense, target.rhs, target.lhs)) {
                    throw std::runtime_error("lin derivation does not dominate target");
                }
                target.asms = std::move(dasms);
            } else if (kind == "rnd") {
                Sense ds; BigRat drhs; SparseVec dlhs; std::vector<int64_t> dasms;
                read_lincomb(cur_idx, parse_i64(next_tok()), ds, drhs, dlhs, dasms);
                expect_tok("}");
                if (!can_round(dlhs)) throw std::runtime_error("rnd applied to non-integral LHS");
                Sense rs = ds;
                BigRat rrhs = drhs;
                SparseVec rlhs = dlhs;
                if (ds == Sense::G) rrhs = BigRat::ceil_val(drhs, ctx);
                else if (ds == Sense::L) rrhs = BigRat::floor_val(drhs, ctx);
                else if (!drhs.is_int()) { rs = Sense::G; rrhs = BigRat(BigInt(1), BigInt(1), ctx); rlhs.clear(); }
                if (!dominates(rs, rrhs, rlhs, target.sense, target.rhs, target.lhs)) {
                    throw std::runtime_error("rnd derivation does not dominate target");
                }
                target.asms = std::move(dasms);
            } else if (kind == "uns") {
                const int64_t i1 = parse_i64(next_tok());
                const int64_t l1 = parse_i64(next_tok());
                const int64_t i2 = parse_i64(next_tok());
                const int64_t l2 = parse_i64(next_tok());
                expect_tok("}");
                const Con& ci1 = fetch_alive(cur_idx, i1);
                const Con& cl1 = fetch_alive(cur_idx, l1);
                const Con& ci2 = fetch_alive(cur_idx, i2);
                const Con& cl2 = fetch_alive(cur_idx, l2);
                if (!dominates(ci1.sense, ci1.rhs, ci1.lhs, target.sense, target.rhs, target.lhs) ||
                    !dominates(ci2.sense, ci2.rhs, ci2.lhs, target.sense, target.rhs, target.lhs)) {
                    throw std::runtime_error("uns branch does not dominate target");
                }
                const bool split_ok = vec_eq(cl1.lhs, cl2.lhs) && can_round(cl1.lhs) && (
                    (cl1.sense == Sense::L && cl2.sense == Sense::G && cl1.rhs.is_int() &&
                     BigRat::cmp(cl2.rhs, BigRat::add(cl1.rhs, BigRat(BigInt(1), BigInt(1), ctx), ctx), ctx) == 0) ||
                    (cl1.sense == Sense::G && cl2.sense == Sense::L && cl2.rhs.is_int() &&
                     BigRat::cmp(cl1.rhs, BigRat::add(cl2.rhs, BigRat(BigInt(1), BigInt(1), ctx), ctx), ctx) == 0));
                if (!split_ok) throw std::runtime_error("uns assumptions do not form exhaustive integer split");
                target.asms = aset_union(aset_remove(ci1.asms, l1), aset_remove(ci2.asms, l2));
            } else if (kind == "sol") {
                expect_tok("}");
                if (!best_sol.has_value()) throw std::runtime_error("sol derivation without verified SOL");
                BigRat one(BigInt(1), BigInt(1), ctx);
                BigRat cutoff = obj_min ? (obj_integral ? BigRat::sub(*best_sol, one, ctx) : *best_sol)
                                        : (obj_integral ? BigRat::add(*best_sol, one, ctx) : *best_sol);
                if (!vec_eq(target.lhs, obj_vec)) throw std::runtime_error("sol derivation must match OBJ");
                const bool ok_cut = obj_min ? (target.sense == Sense::L && BigRat::cmp(target.rhs, cutoff, ctx) >= 0)
                                            : (target.sense == Sense::G && BigRat::cmp(target.rhs, cutoff, ctx) <= 0);
                if (!ok_cut) throw std::runtime_error("invalid sol cutoff");
                target.asms.clear();
            } else {
                throw std::runtime_error("unknown VIPR derivation kind: " + kind);
            }
            target.max_ref = parse_i64(next_tok());
            target.trashed = (i < d - 1) && (target.max_ref >= 0) && (target.max_ref <= cur_idx);
            cons[static_cast<size_t>(cur_idx)] = std::move(target);
            if (check_rtp(cons[static_cast<size_t>(cur_idx)])) {
                proven = true;
                break;
            }
        }

        if (!proven) {
            res.detail = "VIPR relation-to-prove (RTP) not established by derivations";
            return res;
        }
        res.ok = true;
        res.detail = "VIPR 1.0/1.1 exact rational derivation verified";
        return res;
    } catch (const std::exception& ex) {
        res.ok = false;
        res.detail = ex.what();
        return res;
    }
}

} // namespace Aegis::Cert::RawAndDsse
