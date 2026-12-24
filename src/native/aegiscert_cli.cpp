// @doc_ref: DOC-117 | @work_order: AL-DEV-636 (AL-CAP-0074, AL-CAP-0076, AL-CAP-0077, AL-CAP-0087)
// ==============================================================================
// AEGISCERT STANDALONE CLI (packages/aegis-cert/bin/aegiscert)
// Air-gapped portable .acert verifier, inspector, assurance passport generator,
// and blast-radius tool. Requires ZERO Aventine account, ZERO cloud access, and
// ZERO external solvers.
// Supported CLI surface:
//   aegiscert verify <file.acert> [--against-source <file>] [--revoke-checker <id>] [--require-signature] [--json]
//   aegiscert inspect <file.acert> [--json]
//   aegiscert assumptions <file.acert> [--json]
//   aegiscert dependencies <file.acert> [--json]
//   aegiscert capabilities [--json]
//   aegiscert version [--json]
//   aegiscert self-test [--json]   (alias: selftest)
//   aegiscert passport <file.acert> [--against-source <file>] [--svg <out.svg>] [--json]
//   aegiscert pack-demo <out.acert> [--unsigned] [--forged-proof]
//   aegiscert blast-radius <dir> --compromised-checker <id>
//   aegiscert verify-json-verdict (--json-string <raw> | --json-file <path>) [options]
//   aegiscert verify-release-gate --repo-root <dir> --base-sha <sha40> --candidate-sha <sha40> --manifest <file> --authorized-pubkey <hex64> --expected-checker <id> [--json]
//   aegiscert verify-raw (--cnf <file.cnf> --lrat <file.lrat> | --vipr <file.vipr> | --mm <file.mm> [--theorem <label>]) [--json]
//   aegiscert dsse-sign --payload <file> --payload-type <mime> (--seed-hex <hex64> | --demo-seed) [--keyid <id>] --out <out.dsse.json> [--json]
//   aegiscert dsse-verify [<file.dsse.json> | --envelope <file.dsse.json>] --pubkey <hex64|file> [--expected-payload-type <mime>] [--against-payload <file>] [--json]
//   aegiscert verify-lean-audit --axioms-csv <file.csv> [--statement-file <Statements.lean> --expected-sha256 <hex64>] [--dsse <env.dsse.json> --pubkey <hex64|file>] [--allow-axiom <name>...] [--zero-axioms] [--forbid-sorry] [--json]
//   aegiscert spec-readback <file.aeg> [--json]
//   aegiscert check-locked-spec --spec <locked.aeg.spec> --impl <impl.aeg> [--expected-spec-sha256 <hex64>] [--json]
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================

#include "../../include/aegiscert_kernel.hpp"
#include "../../include/aegiscert_raw_and_dsse.hpp"
#include "../../include/aegiscert_lean_audit.hpp"
#include "../../include/aegiscert_spec_readback.hpp"
#include "aegis_sys_jcs_receipt.hpp"
#include <algorithm>
#include <cctype>
#include <climits>
#include <cstdlib>
#include <iostream>
#include <map>
#include <sys/wait.h>
#include <unistd.h>

namespace {

bool has_flag(int argc, char** argv, const std::string& flag) {
    for (int i = 2; i < argc; ++i) {
        if (flag == argv[i]) return true;
    }
    return false;
}

std::string json_escape(const std::string& s) {
    std::ostringstream oss;
    for (char c : s) {
        if (c == '"') oss << "\\\"";
        else if (c == '\\') oss << "\\\\";
        else if (c == '\n') oss << "\\n";
        else if (c == '\r') oss << "\\r";
        else if (c == '\t') oss << "\\t";
        else oss << c;
    }
    return oss.str();
}

bool load_acert_from_disk(const std::filesystem::path& p, Aegis::Cert::PortableAcertArtifact& out, std::string& err) {
    std::ifstream f(p, std::ios::binary);
    if (!f) {
        err = "Cannot open .acert file";
        return false;
    }
    std::ostringstream ss;
    ss << f.rdbuf();
    if (!Aegis::Cert::AegisCertPortableEnvelope::parse_acert_file_text(ss.str(), out)) {
        err = "Malformed .acert syntax";
        return false;
    }
    return true;
}

bool read_entire_file_bytes(const std::filesystem::path& p, std::string& out) {
    std::ifstream f(p, std::ios::binary);
    if (!f) return false;
    std::ostringstream ss;
    ss << f.rdbuf();
    out = ss.str();
    return f.good() || f.eof();
}

bool is_lower_hex_exact(const std::string& s, size_t expected_len) {
    if (s.size() != expected_len) return false;
    for (char c : s) {
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    return true;
}

std::string trim_ascii_ws(const std::string& s) {
    size_t b = 0;
    while (b < s.size() && (s[b] == ' ' || s[b] == '\t' || s[b] == '\r' || s[b] == '\n')) ++b;
    size_t e = s.size();
    while (e > b && (s[e - 1] == ' ' || s[e - 1] == '\t' || s[e - 1] == '\r' || s[e - 1] == '\n')) --e;
    return s.substr(b, e - b);
}

std::string format_verify_verdict_json(
    const Aegis::Cert::PortableAcertArtifact& art,
    const Aegis::Cert::AcertOfflineVerificationReport& rep
) {
    std::ostringstream oss;
    oss << "{\"ok\":" << (rep.overall_verdict == 1 ? "true" : "false")
        << ",\"claimIdentity\":\"" << json_escape(art.claim_identity) << "\""
        << ",\"checkerIdentity\":\"" << json_escape(art.checker_identity) << "\""
        << ",\"signerPubkeyHex\":\"" << json_escape(art.signer_pubkey_hex) << "\""
        << ",\"signaturePresent\":" << (rep.signature_present ? "true" : "false")
        << ",\"signatureValid\":" << (rep.signature_valid ? "true" : "false")
        << ",\"signatureStatus\":\"" << json_escape(rep.signature_status) << "\""
        << ",\"translationVerdict\":" << rep.translation_verdict
        << ",\"dependencyVerdict\":" << rep.dependency_verdict
        << ",\"sourceIdentityStatus\":\"" << json_escape(rep.source_identity_status) << "\""
        << ",\"mathematicalVerdict\":" << rep.mathematical_verdict
        << ",\"mathematicalVerdictName\":\"" << Aegis::Cert::verdict_name(rep.mathematical_verdict) << "\""
        << ",\"applicabilityVerdict\":" << rep.applicability_verdict
        << ",\"overallVerdict\":" << rep.overall_verdict
        << ",\"overallVerdictName\":\"" << Aegis::Cert::verdict_name(rep.overall_verdict) << "\""
        << ",\"networkRequired\":false"
        << ",\"detail\":\"" << json_escape(rep.detail) << "\"}";
    return oss.str();
}

enum class StrictJsonKind { STRING, INT64, BOOL };

struct StrictJsonValue {
    StrictJsonKind kind = StrictJsonKind::STRING;
    std::string str_val;
    int64_t int_val = 0;
    bool bool_val = false;
};

class StrictFlatJsonObjectParser {
public:
    static bool parse(const std::string& src, std::map<std::string, StrictJsonValue>& out_map, std::string& err) {
        out_map.clear();
        size_t i = 0;
        skip_ws(src, i);
        if (i >= src.size() || src[i] != '{') {
            err = "Expected top-level JSON object '{'";
            return false;
        }
        ++i;
        skip_ws(src, i);
        if (i < src.size() && src[i] == '}') {
            ++i;
            skip_ws(src, i);
            if (i != src.size()) {
                err = "Trailing bytes after JSON object '}'";
                return false;
            }
            return true;
        }
        while (true) {
            skip_ws(src, i);
            std::string key;
            if (!parse_string(src, i, key, err)) return false;
            if (out_map.find(key) != out_map.end()) {
                err = "Duplicate JSON key: " + key;
                return false;
            }
            skip_ws(src, i);
            if (i >= src.size() || src[i] != ':') {
                err = "Expected ':' after JSON key: " + key;
                return false;
            }
            ++i;
            skip_ws(src, i);
            StrictJsonValue val{};
            if (!parse_scalar_value(src, i, val, err)) return false;
            out_map.emplace(std::move(key), std::move(val));
            skip_ws(src, i);
            if (i >= src.size()) {
                err = "Unterminated JSON object";
                return false;
            }
            if (src[i] == ',') {
                ++i;
                continue;
            }
            if (src[i] == '}') {
                ++i;
                break;
            }
            err = "Expected ',' or '}' in JSON object";
            return false;
        }
        skip_ws(src, i);
        if (i != src.size()) {
            err = "Trailing non-whitespace tokens after JSON object";
            return false;
        }
        return true;
    }

private:
    static void skip_ws(const std::string& s, size_t& i) {
        while (i < s.size() && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n')) ++i;
    }

    static bool parse_string(const std::string& s, size_t& i, std::string& out, std::string& err) {
        out.clear();
        if (i >= s.size() || s[i] != '"') {
            err = "Expected JSON string '\"'";
            return false;
        }
        ++i;
        while (i < s.size()) {
            const unsigned char uc = static_cast<unsigned char>(s[i]);
            if (uc < 0x20u) {
                err = "Unescaped control character in JSON string";
                return false;
            }
            if (s[i] == '"') {
                ++i;
                return true;
            }
            if (s[i] == '\\') {
                ++i;
                if (i >= s.size()) {
                    err = "Unterminated escape in JSON string";
                    return false;
                }
                const char esc = s[i++];
                switch (esc) {
                    case '"': out.push_back('"'); break;
                    case '\\': out.push_back('\\'); break;
                    case '/': out.push_back('/'); break;
                    case 'b': out.push_back('\b'); break;
                    case 'f': out.push_back('\f'); break;
                    case 'n': out.push_back('\n'); break;
                    case 'r': out.push_back('\r'); break;
                    case 't': out.push_back('\t'); break;
                    default:
                        err = "Unsupported escape sequence in strict JSON string";
                        return false;
                }
            } else {
                out.push_back(s[i++]);
            }
        }
        err = "Unterminated JSON string";
        return false;
    }

    static bool parse_scalar_value(const std::string& s, size_t& i, StrictJsonValue& out, std::string& err) {
        if (i >= s.size()) {
            err = "Unexpected end of JSON input";
            return false;
        }
        if (s[i] == '"') {
            out.kind = StrictJsonKind::STRING;
            return parse_string(s, i, out.str_val, err);
        }
        if (s.compare(i, 4, "true") == 0 && is_delim(s, i + 4)) {
            out.kind = StrictJsonKind::BOOL;
            out.bool_val = true;
            i += 4;
            return true;
        }
        if (s.compare(i, 5, "false") == 0 && is_delim(s, i + 5)) {
            out.kind = StrictJsonKind::BOOL;
            out.bool_val = false;
            i += 5;
            return true;
        }
        if (s[i] == '-' || (s[i] >= '0' && s[i] <= '9')) {
            out.kind = StrictJsonKind::INT64;
            const bool neg = (s[i] == '-');
            if (neg) ++i;
            if (i >= s.size() || s[i] < '0' || s[i] > '9') {
                err = "Invalid JSON integer after '-'";
                return false;
            }
            const size_t first_digit = i;
            uint64_t acc = 0;
            while (i < s.size() && s[i] >= '0' && s[i] <= '9') {
                const uint64_t d = static_cast<uint64_t>(s[i] - '0');
                const uint64_t lim = neg ? (static_cast<uint64_t>(LLONG_MAX) + 1ULL)
                                         : static_cast<uint64_t>(LLONG_MAX);
                if (acc > (lim - d) / 10ULL) {
                    err = "JSON integer overflow";
                    return false;
                }
                acc = acc * 10ULL + d;
                ++i;
            }
            if ((i - first_digit) > 1 && s[first_digit] == '0') {
                err = "Leading zero forbidden in JSON integer";
                return false;
            }
            if (neg && acc == 0ULL) {
                err = "Negative zero '-0' forbidden in strict verdict integer";
                return false;
            }
            if (!is_delim(s, i)) {
                err = "Fractional, exponential, or malformed trailing token in strict JSON integer";
                return false;
            }
            if (neg) {
                if (acc == static_cast<uint64_t>(LLONG_MAX) + 1ULL) out.int_val = LLONG_MIN;
                else out.int_val = -static_cast<int64_t>(acc);
            } else {
                out.int_val = static_cast<int64_t>(acc);
            }
            return true;
        }
        err = "Unsupported or malformed JSON value token";
        return false;
    }

    static bool is_delim(const std::string& s, size_t idx) {
        if (idx >= s.size()) return true;
        const char c = s[idx];
        return c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ',' || c == '}';
    }
};

bool validate_strict_acert_verdict_json(
    const std::string& raw_json,
    const std::string& expected_claim,
    const std::string& expected_checker,
    const std::string& authorized_pubkey,
    std::string& err
) {
    std::map<std::string, StrictJsonValue> m;
    if (!StrictFlatJsonObjectParser::parse(raw_json, m, err)) return false;

    auto req_bool = [&](const char* k, bool exp) -> bool {
        const auto it = m.find(k);
        if (it == m.end() || it->second.kind != StrictJsonKind::BOOL) {
            err = std::string("Missing or non-Boolean field: ") + k;
            return false;
        }
        if (it->second.bool_val != exp) {
            err = std::string("Boolean field mismatch on ") + k;
            return false;
        }
        return true;
    };
    auto req_int = [&](const char* k, int64_t exp) -> bool {
        const auto it = m.find(k);
        if (it == m.end() || it->second.kind != StrictJsonKind::INT64) {
            err = std::string("Missing or non-integer field: ") + k;
            return false;
        }
        if (it->second.int_val != exp) {
            err = std::string("Exact integer verdict mismatch on ") + k +
                  " (got " + std::to_string(it->second.int_val) + ", expected " + std::to_string(exp) + ")";
            return false;
        }
        return true;
    };
    auto req_str = [&](const char* k, const std::string& exp, bool exact_match) -> bool {
        const auto it = m.find(k);
        if (it == m.end() || it->second.kind != StrictJsonKind::STRING || it->second.str_val.empty()) {
            err = std::string("Missing or non-string field: ") + k;
            return false;
        }
        if (exact_match && it->second.str_val != exp) {
            err = std::string("Exact string mismatch on ") + k +
                  " (got '" + it->second.str_val + "', expected '" + exp + "')";
            return false;
        }
        return true;
    };

    if (!req_bool("ok", true)) return false;
    if (!req_int("overallVerdict", 1)) return false;
    if (!req_str("overallVerdictName", "VERIFIED_UNSAT", true)) return false;
    if (!req_int("mathematicalVerdict", 1)) return false;
    if (!req_str("mathematicalVerdictName", "VERIFIED_UNSAT", true)) return false;
    if (!req_int("translationVerdict", 1)) return false;
    if (!req_int("dependencyVerdict", 1)) return false;
    if (!req_int("applicabilityVerdict", 1)) return false;
    if (!req_bool("signaturePresent", true)) return false;
    if (!req_bool("signatureValid", true)) return false;
    if (!req_str("signatureStatus", "VALID", true)) return false;
    if (!req_str("sourceIdentityStatus", "MATCH", true)) return false;
    if (!req_bool("networkRequired", false)) return false;
    if (!req_str("claimIdentity", expected_claim, !expected_claim.empty())) return false;
    if (!expected_checker.empty() && !req_str("checkerIdentity", expected_checker, true)) return false;
    if (!authorized_pubkey.empty() && !req_str("signerPubkeyHex", authorized_pubkey, true)) return false;
    return true;
}

struct SubprocessResult {
    bool spawned = false;
    int exit_code = -1;
    std::string stdout_bytes;
};

SubprocessResult run_git_execvp_capture(const std::string& repo_root, const std::vector<std::string>& git_args) {
    SubprocessResult res{};
    int pfd[2]{-1, -1};
    if (::pipe(pfd) != 0) return res;

    const pid_t pid = ::fork();
    if (pid < 0) {
        ::close(pfd[0]);
        ::close(pfd[1]);
        return res;
    }
    if (pid == 0) {
        ::close(pfd[0]);
        (void)::dup2(pfd[1], STDOUT_FILENO);
        ::close(pfd[1]);
        std::vector<std::string> full_args;
        full_args.reserve(git_args.size() + 3);
        full_args.push_back("git");
        full_args.push_back("-C");
        full_args.push_back(repo_root);
        for (const auto& a : git_args) full_args.push_back(a);
        std::vector<char*> argv_ptrs;
        argv_ptrs.reserve(full_args.size() + 1);
        for (auto& s : full_args) argv_ptrs.push_back(s.data());
        argv_ptrs.push_back(nullptr);
        ::execvp("git", argv_ptrs.data());
        ::_exit(127);
    }

    ::close(pfd[1]);
    res.spawned = true;
    char buf[8192];
    while (true) {
        const ssize_t n = ::read(pfd[0], buf, sizeof(buf));
        if (n > 0) res.stdout_bytes.append(buf, static_cast<size_t>(n));
        else break;
    }
    ::close(pfd[0]);
    int status = 0;
    if (::waitpid(pid, &status, 0) == pid && WIFEXITED(status)) {
        res.exit_code = WEXITSTATUS(status);
    }
    return res;
}

struct ReleaseManifestRow {
    std::string rel_acert_path;
    std::string expected_acert_sha256;
    std::string expected_rs_sha256;
    std::string expected_claim_id;
};

bool parse_release_manifest_text(
    const std::string& text,
    std::vector<ReleaseManifestRow>& out_rows,
    std::string& err
) {
    out_rows.clear();
    std::istringstream iss(text);
    std::string line;
    size_t line_no = 0;
    while (std::getline(iss, line)) {
        ++line_no;
        const std::string t = trim_ascii_ws(line);
        if (t.empty() || t[0] == '#') continue;
        std::vector<std::string> cols;
        size_t start = 0;
        while (true) {
            const size_t bar = t.find('|', start);
            if (bar == std::string::npos) {
                cols.push_back(t.substr(start));
                break;
            }
            cols.push_back(t.substr(start, bar - start));
            start = bar + 1;
        }
        if (cols.size() != 4) {
            err = "Manifest line " + std::to_string(line_no) + " must have 4 '|'-separated columns";
            return false;
        }
        ReleaseManifestRow row{cols[0], cols[1], cols[2], cols[3]};
        if (row.rel_acert_path.size() <= 6 ||
            row.rel_acert_path.substr(row.rel_acert_path.size() - 6) != ".acert" ||
            row.rel_acert_path.find("..") != std::string::npos ||
            row.rel_acert_path[0] == '/') {
            err = "Invalid relative .acert path on manifest line " + std::to_string(line_no);
            return false;
        }
        if (!is_lower_hex_exact(row.expected_acert_sha256, 64) ||
            !is_lower_hex_exact(row.expected_rs_sha256, 64)) {
            err = "Invalid 64-char hex SHA-256 digest on manifest line " + std::to_string(line_no);
            return false;
        }
        const std::string rel_rs = row.rel_acert_path.substr(0, row.rel_acert_path.size() - 6) + ".rs";
        const std::string base_rs = std::filesystem::path(rel_rs).filename().generic_string();
        if (row.expected_claim_id != ("R97-F01::" + base_rs)) {
            err = "Claim ID does not match canonical R97-F01::<basename>.rs on manifest line " + std::to_string(line_no);
            return false;
        }
        if (!out_rows.empty() && !(out_rows.back().rel_acert_path < row.rel_acert_path)) {
            err = "Manifest paths must be strictly sorted and deduplicated at line " + std::to_string(line_no);
            return false;
        }
        out_rows.push_back(std::move(row));
    }
    if (out_rows.empty()) {
        err = "Release manifest is empty";
        return false;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    using namespace Aegis::Cert;
    const std::string cmd = (argc > 1) ? argv[1] : "self-test";
    const bool want_json = has_flag(argc, argv, "--json");

    if (cmd == "--help" || cmd == "-h" || cmd == "help") {
        std::cout << "AegisCert (bin/aegiscert) - Standalone Air-Gapped .acert Proof Verifier & Assurance Passport Kernel\n"
                  << "Usage:\n"
                  << "  aegiscert verify <file.acert> [--against-source <file>] [--revoke-checker <id>] [--require-signature] [--json]\n"
                  << "  aegiscert verify-raw (--cnf <file.cnf> --lrat <file.lrat> | --vipr <file.vipr> | --mm <file.mm> [--theorem <label>]) [--json]\n"
                  << "  aegiscert verify-lean-audit --axioms-csv <file.csv> [--statement-file <Statements.lean> --expected-sha256 <hex64>] [--dsse <env.dsse.json> --pubkey <hex64|file>] [--allow-axiom <name>...] [--zero-axioms] [--forbid-sorry] [--json]\n"
                  << "  aegiscert spec-readback <file.aeg> [--json]\n"
                  << "  aegiscert check-locked-spec --spec <locked.aeg.spec> --impl <impl.aeg> [--expected-spec-sha256 <hex64>] [--json]\n"
                  << "  aegiscert dsse-sign --payload <file> --payload-type <mime> (--seed-hex <hex64> | --demo-seed) [--keyid <id>] --out <out.dsse.json> [--json]\n"
                  << "  aegiscert dsse-verify [<file.dsse.json> | --envelope <file.dsse.json>] --pubkey <hex64|file> [--expected-payload-type <mime>] [--against-payload <file>] [--json]\n"
                  << "  aegiscert inspect <file.acert> [--json]\n"
                  << "  aegiscert passport <file.acert> [--against-source <file>] [--spec <locked.aeg.spec>] [--expected-spec-sha256 <hex64>] [--svg <out.svg>] [--json]\n"
                  << "  aegiscert assumptions <file.acert> [--json]\n"
                  << "  aegiscert dependencies <file.acert> [--json]\n"
                  << "  aegiscert capabilities [--json]\n"
                  << "  aegiscert self-test [--json]\n"
                  << "  aegiscert pack-demo <out.acert> [--unsigned] [--forged-proof]\n"
                  << "  aegiscert blast-radius <dir> --compromised-checker <id>\n"
                  << "  aegiscert verify-json-verdict (--json-string <raw> | --json-file <path>) [--expected-claim <id>] [--expected-checker <id>] [--authorized-pubkey <hex64>] [--json]\n"
                  << "  aegiscert verify-release-gate --repo-root <dir> --base-sha <sha40> --candidate-sha <sha40> --manifest <file> --authorized-pubkey <hex64> --expected-checker <id> [--json]\n"
                  << "  aegiscert version [--json]\n";
        return 0;
    }

    if (cmd == "version" || cmd == "--version") {
        ImplementationCorrespondenceRecord corr{};
        if (want_json) {
            std::cout << "{\"ok\":true,\"product\":\"AL-PROD-0025\",\"name\":\"aegiscert\",\"version\":\"1.2.0\""
                      << ",\"formatVersion\":\"aegiscert-acert-v1\""
                      << ",\"checkerIdentity\":\"aegiscert_standalone_rocq911_v1\""
                      << ",\"ruleSoundness\":\"" << corr.rule_soundness_status << "\""
                      << ",\"referenceChecker\":\"" << corr.reference_checker_status << "\""
                      << ",\"nativeChecker\":\"" << corr.native_cpp20_status << "\""
                      << ",\"nativeEquivalenceProof\":\"" << corr.native_cpp20_equivalence_proof << "\""
                      << ",\"networkRequired\":false}\n";
        } else {
            std::cout << "AegisCert Standalone Mathematical Trust Engine v1.2.0 (AL-PROD-0025)\n"
                      << "  Format version:            aegiscert-acert-v1\n"
                      << "  Rule soundness:            " << corr.rule_soundness_status << "\n"
                      << "  Reference implementation:  " << corr.reference_checker_status << "\n"
                      << "  Native C++20 checker:      " << corr.native_cpp20_status << "\n"
                      << "  Native equivalence proof:  " << corr.native_cpp20_equivalence_proof << "\n"
                      << "  Network required:          NO\n";
        }
        return 0;
    }

    if (cmd == "capabilities") {
        ImplementationCorrespondenceRecord corr{};
        if (want_json) {
            std::cout << "{\"ok\":true,\"product\":\"AL-PROD-0025\""
                      << ",\"supportedProofCalculi\":[\"TSEITIN_LRAT_RUP_V1\",\"FARKAS_CG_BIGNUM_V1\",\"POLY_RING_Z_MOD2W_V1\",\"POLY_RING_PRIME_MOD_V1\",\"METAMATH_MM_V1\",\"SYNTACTIC_FALSE_V1\"]"
                      << ",\"supportedWitnessChecks\":[\"BOOL_AST_WITNESS\",\"LINEAR_RATIONAL_WITNESS\",\"QF_BV_CIRCUIT_WITNESS\",\"QF_ABV_MCCARTHY_WITNESS\",\"PRIME_MOD_HOMOMORPHISM_WITNESS\"]"
                      << ",\"supportedAuditModules\":[\"IN_TOTO_DSSE_V1_ED25519\",\"LEAN4_AXIOM_AND_SPEC_AUDIT_V1\",\"LOCKED_SPEC_READBACK_V1\"]"
                      << ",\"orthogonalSignatureValidation\":true"
                      << ",\"offlineAirGapped\":true"
                      << ",\"ruleSoundness\":\"" << corr.rule_soundness_status << "\""
                      << ",\"nativeChecker\":\"" << corr.native_cpp20_status << "\""
                      << ",\"nativeEquivalenceProof\":\"" << corr.native_cpp20_equivalence_proof << "\""
                      << ",\"externalOrgCertification\":\"NOT_CLAIMED\"}\n";
        } else {
            std::cout << "Supported Proof Calculi:\n"
                      << "  - TSEITIN_LRAT_RUP_V1     (Boolean gate translation + RUP/LRAT refutation)\n"
                      << "  - FARKAS_CG_BIGNUM_V1     (Checked __int128 + arbitrary-precision BIGNUM Farkas & Chvatal-Gomory cuts)\n"
                      << "  - POLY_RING_Z_MOD2W_V1    (Sparse multivariate polynomial ring normalizer over Z and Z/2^w Z)\n"
                      << "  - POLY_RING_PRIME_MOD_V1  (Clean-room <250-LOC guard-bit 4-var packed monomial + preinv mod-p verifier)\n"
                      << "  - METAMATH_MM_V1          (Clean-room <250-LOC Metamath .mm substitution & $d verifier)\n"
                      << "  - SYNTACTIC_FALSE_V1      (Balanced S-expression top-level contradiction)\n"
                      << "Assurance Boundaries:\n"
                      << "  - Rule soundness:       " << corr.rule_soundness_status << "\n"
                      << "  - Native C++20 status:  " << corr.native_cpp20_status << "\n"
                      << "  - Native equivalence:   " << corr.native_cpp20_equivalence_proof << "\n"
                      << "  - External org cert:    NOT_CLAIMED\n";
        }
        return 0;
    }

    if (cmd == "selftest" || cmd == "self-test") {
        const std::vector<BoolAstNode> dag = {
            {1, BoolGateOp::INPUT_VAR, 0, 0},
            {2, BoolGateOp::NOT_OP, 1, 0},
            {3, BoolGateOp::AND_OP, 1, 2}
        };
        const auto cnf = AegisCertLratAndTranslationVerifier::canonical_tseitin_cnf(dag, 3);
        const std::vector<LratStep> lrat = {{7, {}, {6, 3, 4, 1}}};

        PortableAcertArtifact art{};
        art.claim_identity = "SELFTEST-TSEITIN-LRAT-001";
        art.formal_proposition = "UNSAT(x1 /\\ ~x1)";
        art.source_path = "selftest.aeg";
        art.source_sha256 = sha256_hex("selftest_source_v1");
        art.dep_closure_sha256 = art.source_sha256;
        art.proof_calculus = "TSEITIN_LRAT_RUP_V1";
        art.rocq_soundness_sha256 = std::filesystem::exists("packages/aegis-cert/rocq/AegisCertSoundness.v")
            ? sha256_file_hex("packages/aegis-cert/rocq/AegisCertSoundness.v")
            : sha256_hex("rocq_soundness_embedded");
        art.assumptions_summary = "Propositional contradiction x1 & !x1";
        art.coverage_limitations = "Propositional Boolean kernel self-test";
        art.bool_root_lit = 3;
        art.bool_dag = dag;
        art.dimacs_cnf_text = AegisCertLratAndTranslationVerifier::serialize_dimacs_cnf(cnf);
        art.ascii_lrat_text = AegisCertLratAndTranslationVerifier::serialize_ascii_lrat(lrat);

        // 1. Signed valid self-test
        std::array<unsigned char, 32> seed{};
        for (size_t i = 0; i < 32; ++i) seed[i] = static_cast<unsigned char>(0xA3u + i);
        const bool sealed = AegisCertPortableEnvelope::seal_acert_artifact(art, seed);
        const std::string wire = AegisCertPortableEnvelope::serialize_full_acert_file(art);
        PortableAcertArtifact parsed{};
        const bool parsed_ok = AegisCertPortableEnvelope::parse_acert_file_text(wire, parsed);
        const auto rep = AegisCertPortableEnvelope::verify_acert_offline(parsed);

        // 2. Orthogonal unsigned-valid self-test
        PortableAcertArtifact unsig = art;
        AegisCertPortableEnvelope::finalize_unsigned_acert_manifest(unsig);
        PortableAcertArtifact unsig_parsed{};
        const bool unsig_parsed_ok = AegisCertPortableEnvelope::parse_acert_file_text(
            AegisCertPortableEnvelope::serialize_full_acert_file(unsig), unsig_parsed);
        const auto unsig_rep = AegisCertPortableEnvelope::verify_acert_offline(unsig_parsed);

        // 3. Orthogonal signed-forged self-test (valid signature over invalid proof!)
        PortableAcertArtifact signed_forged = art;
        signed_forged.ascii_lrat_text = AegisCertLratAndTranslationVerifier::serialize_ascii_lrat({{7, {}, {6, 3}}});
        const bool sf_sealed = AegisCertPortableEnvelope::seal_acert_artifact(signed_forged, seed);
        const auto sf_rep = AegisCertPortableEnvelope::verify_acert_offline(signed_forged);

        // 4. Polynomial Ring POLY_RING_Z_MOD2W_V1 round-trip self-test ((x + y)*(x - y) == x*x - y*y mod 2^64)
        PortableAcertArtifact poly_art{};
        poly_art.claim_identity = "SELFTEST-POLY-RING-001";
        poly_art.formal_proposition = "forall x y: bv64, (x + y)*(x - y) == x*x - y*y";
        poly_art.source_path = "selftest_poly.aeg";
        poly_art.source_sha256 = art.source_sha256;
        poly_art.dep_closure_sha256 = art.source_sha256;
        poly_art.proof_calculus = "POLY_RING_Z_MOD2W_V1";
        poly_art.poly_mod_bits = 64;
        poly_art.poly_nodes = {
            {PolyOp::VAR, 0, 0, 0},   // 0: x
            {PolyOp::VAR, 1, 0, 0},   // 1: y
            {PolyOp::ADD, 0, 1, 0},   // 2: x + y
            {PolyOp::SUB, 0, 1, 0},   // 3: x - y
            {PolyOp::MUL, 2, 3, 0},   // 4: (x + y)*(x - y)
            {PolyOp::MUL, 0, 0, 0},   // 5: x*x
            {PolyOp::MUL, 1, 1, 0},   // 6: y*y
            {PolyOp::SUB, 5, 6, 0}    // 7: x*x - y*y
        };
        poly_art.poly_lhs_idx = 4;
        poly_art.poly_rhs_idx = 7;
        const bool poly_sealed = AegisCertPortableEnvelope::seal_acert_artifact(poly_art, seed);
        PortableAcertArtifact poly_parsed{};
        const bool poly_parsed_ok = AegisCertPortableEnvelope::parse_acert_file_text(
            AegisCertPortableEnvelope::serialize_full_acert_file(poly_art), poly_parsed);
        const auto poly_rep = AegisCertPortableEnvelope::verify_acert_offline(poly_parsed);

        // 5. Clean-Room Metamath METAMATH_MM_V1 round-trip self-test (|- ( p -> p ))
        PortableAcertArtifact mm_art{};
        mm_art.claim_identity = "SELFTEST-METAMATH-ID-001";
        mm_art.formal_proposition = "|- ( p -> p )";
        mm_art.source_path = "selftest_id.mm";
        mm_art.source_sha256 = art.source_sha256;
        mm_art.dep_closure_sha256 = art.source_sha256;
        mm_art.proof_calculus = "METAMATH_MM_V1";
        mm_art.metamath_target_label = "id";
        mm_art.metamath_db_text =
            "$c ( ) -> wff |- $.\n"
            "$v p q r $.\n"
            "wp $f wff p $. wq $f wff q $. wr $f wff r $.\n"
            "wi $a wff ( p -> q ) $.\n"
            "ax-1 $a |- ( p -> ( q -> p ) ) $.\n"
            "ax-2 $a |- ( ( p -> ( q -> r ) ) -> ( ( p -> q ) -> ( p -> r ) ) ) $.\n"
            "${ mp.1 $e |- p $. mp.2 $e |- ( p -> q ) $. ax-mp $a |- q $. $}\n"
            "id $p |- ( p -> p ) $= wp wp wp wi wi wp wp wi wp wp ax-1 wp wp wp wi wp wi wi wp wp wp wi wi wp wp wi wi wp wp wp wi ax-1 wp wp wp wi wp ax-2 ax-mp ax-mp $.\n";
        const bool mm_sealed = AegisCertPortableEnvelope::seal_acert_artifact(mm_art, seed);
        PortableAcertArtifact mm_parsed{};
        const bool mm_parsed_ok = AegisCertPortableEnvelope::parse_acert_file_text(
            AegisCertPortableEnvelope::serialize_full_acert_file(mm_art), mm_parsed);
        const auto mm_rep = AegisCertPortableEnvelope::verify_acert_offline(mm_parsed);

        // 6. Clean-Room Packed Monomial + Preinv Prime-Mod POLY_RING_PRIME_MOD_V1 self-test (mod 2^61 - 1)
        PortableAcertArtifact pmod_art = poly_art;
        pmod_art.claim_identity = "SELFTEST-PACKED-PRIME-MOD-001";
        pmod_art.proof_calculus = "POLY_RING_PRIME_MOD_V1";
        pmod_art.poly_prime_mod = 2305843009213693951ULL;
        const bool pmod_sealed = AegisCertPortableEnvelope::seal_acert_artifact(pmod_art, seed);
        PortableAcertArtifact pmod_parsed{};
        const bool pmod_parsed_ok = AegisCertPortableEnvelope::parse_acert_file_text(
            AegisCertPortableEnvelope::serialize_full_acert_file(pmod_art), pmod_parsed);
        const auto pmod_rep = AegisCertPortableEnvelope::verify_acert_offline(pmod_parsed);

        const bool ok = (sealed && parsed_ok && rep.overall_verdict == 1 && rep.signature_valid && rep.mathematical_verdict == 1 &&
                         unsig_parsed_ok && unsig_rep.signature_status == "NOT_PRESENT" && unsig_rep.mathematical_verdict == 1 &&
                         sf_sealed && sf_rep.signature_status == "VALID" && sf_rep.mathematical_verdict == -9710 && sf_rep.overall_verdict == -9710 &&
                         poly_sealed && poly_parsed_ok && poly_rep.overall_verdict == 1 && poly_rep.mathematical_verdict == 1 &&
                         mm_sealed && mm_parsed_ok && mm_rep.overall_verdict == 1 && mm_rep.mathematical_verdict == 1 &&
                         pmod_sealed && pmod_parsed_ok && pmod_rep.overall_verdict == 1 && pmod_rep.mathematical_verdict == 1);

        std::cout << "{\"ok\":" << (ok ? "true" : "false")
                  << ",\"product\":\"AL-PROD-0025\""
                  << ",\"checker\":\"aegiscert_standalone_rocq911_v1\""
                  << ",\"offlineAcertVerified\":" << (rep.overall_verdict == 1 ? "true" : "false")
                  << ",\"polyRingAcertVerified\":" << (poly_rep.overall_verdict == 1 ? "true" : "false")
                  << ",\"packedPrimeModAcertVerified\":" << (pmod_rep.overall_verdict == 1 ? "true" : "false")
                  << ",\"metamathAcertVerified\":" << (mm_rep.overall_verdict == 1 ? "true" : "false")
                  << ",\"orthogonalUnsignedValidVerified\":" << (unsig_rep.mathematical_verdict == 1 ? "true" : "false")
                  << ",\"orthogonalSignedForgedRejected\":" << (sf_rep.overall_verdict == -9710 ? "true" : "false")
                  << ",\"sovereignSigEd25519Valid\":" << (rep.signature_valid ? "true" : "false")
                  << ",\"verdict\":" << rep.overall_verdict
                  << ",\"verdictName\":\"" << verdict_name(rep.overall_verdict) << "\"}\n";
        return ok ? 0 : 1;
    }

    if (cmd == "pack-metamath" && argc >= 3) {
        const std::filesystem::path out_file = argv[2];
        const bool make_forged = has_flag(argc, argv, "--forged-proof");
        PortableAcertArtifact art{};
        art.claim_identity = "DEMO-METAMATH-DISJOINT-001";
        art.formal_proposition = "|- A. x x = x";
        art.source_path = "demo_metamath.mm";
        art.source_sha256 = sha256_hex("transaction_engine_v1");
        art.dep_closure_sha256 = art.source_sha256;
        art.proof_calculus = "METAMATH_MM_V1";
        art.rocq_ref_checked = !make_forged;
        art.assumptions_summary = "First-order substitution with explicit $d disjoint-variable condition";
        art.coverage_limitations = "Clean-room <250-LOC Metamath TCB demo bundle";
        art.metamath_target_label = "thm1";
        art.metamath_db_text = make_forged
            ? "$c wff |- A. = $.\n$v x y $.\nvx $f wff x $. vy $f wff y $.\n"
              "${ $d x y $. ax-d $a |- A. x y = y $. $}\n"
              "thm1 $p |- A. x x = x $= vx vx ax-d $.\n"
            : "$c wff |- A. = $.\n$v x y $.\nvx $f wff x $. vy $f wff y $.\n"
              "${ $d x y $. ax-d $a |- A. x y = y $. $}\n"
              "$d x y $.\n"
              "thm1 $p |- A. x y = y $= vx vy ax-d $.\n";
        if (!make_forged) art.formal_proposition = "|- A. x y = y";
        std::array<unsigned char, 32> seed{};
        for (size_t i = 0; i < 32; ++i) seed[i] = static_cast<unsigned char>(0x77u ^ i);
        if (!AegisCertPortableEnvelope::seal_acert_artifact(art, seed)) return 1;
        std::error_code ec;
        if (out_file.has_parent_path()) std::filesystem::create_directories(out_file.parent_path(), ec);
        std::ofstream out(out_file, std::ios::binary);
        out << AegisCertPortableEnvelope::serialize_full_acert_file(art);
        std::cout << "{\"ok\":true,\"written\":\"" << json_escape(out_file.generic_string())
                  << "\",\"forgedProof\":" << (make_forged ? "true" : "false")
                  << ",\"bodySha256\":\"" << art.canonical_body_sha256 << "\"}\n";
        return 0;
    }

    if (cmd == "pack-demo" && argc >= 3) {
        const std::filesystem::path out_file = argv[2];
        const bool make_unsigned = has_flag(argc, argv, "--unsigned");
        const bool make_forged = has_flag(argc, argv, "--forged-proof");

        const std::vector<BoolAstNode> dag = {
            {1, BoolGateOp::INPUT_VAR, 0, 0},
            {2, BoolGateOp::NOT_OP, 1, 0},
            {3, BoolGateOp::AND_OP, 1, 2}
        };
        const auto cnf = AegisCertLratAndTranslationVerifier::canonical_tseitin_cnf(dag, 3);
        const std::vector<LratStep> lrat = make_forged
            ? std::vector<LratStep>{{7, {}, {6, 3}}}
            : std::vector<LratStep>{{7, {}, {6, 3, 4, 1}}};

        PortableAcertArtifact art{};
        art.claim_identity = "DEMO-TRANSACTION-ENGINE-INVARIANT-001";
        art.formal_proposition = "forall bal, debit <= bal -> bal - debit >= 0";
        art.source_path = "transaction_engine.aeg";
        art.source_sha256 = sha256_hex("transaction_engine_v1");
        art.dep_closure_sha256 = art.source_sha256;
        art.proof_calculus = "TSEITIN_LRAT_RUP_V1";
        // AL-DEV-855 (P0-A5): Never claim external cake_lpr / rocq_ref checks ran when pack-demo did not invoke them!
        art.cake_lpr_externally_checked = false;
        art.rocq_ref_checked = false;
        art.assumptions_summary = "Demo self-test fixture only (not a production formal verification passport)";
        art.coverage_limitations = "Static arithmetic conservation proof; physical hardware ECC out of scope";
        art.bool_root_lit = 3;
        art.bool_dag = dag;
        art.dimacs_cnf_text = AegisCertLratAndTranslationVerifier::serialize_dimacs_cnf(cnf);
        art.ascii_lrat_text = AegisCertLratAndTranslationVerifier::serialize_ascii_lrat(lrat);

        if (make_unsigned) {
            AegisCertPortableEnvelope::finalize_unsigned_acert_manifest(art);
        } else {
            std::array<unsigned char, 32> seed{};
            for (size_t i = 0; i < 32; ++i) seed[i] = static_cast<unsigned char>(0x5Au ^ i);
            if (!AegisCertPortableEnvelope::seal_acert_artifact(art, seed)) return 1;
        }

        std::error_code ec;
        if (out_file.has_parent_path()) std::filesystem::create_directories(out_file.parent_path(), ec);
        std::ofstream out(out_file, std::ios::binary);
        out << AegisCertPortableEnvelope::serialize_full_acert_file(art);
        std::cout << "{\"ok\":true,\"written\":\"" << json_escape(out_file.generic_string())
                  << "\",\"unsigned\":" << (make_unsigned ? "true" : "false")
                  << ",\"forgedProof\":" << (make_forged ? "true" : "false")
                  << ",\"bodySha256\":\"" << art.canonical_body_sha256 << "\"}\n";
        return 0;
    }

    if ((cmd == "inspect" || cmd == "assumptions" || cmd == "dependencies") && argc >= 3) {
        PortableAcertArtifact art{};
        std::string err;
        if (!load_acert_from_disk(argv[2], art, err)) {
            std::cout << "{\"ok\":false,\"verdict\":-9731,\"detail\":\"" << json_escape(err) << "\"}\n";
            return 1;
        }
        if (cmd == "inspect") {
            if (want_json) {
                std::cout << "{\"ok\":true,\"formatVersion\":\"" << json_escape(art.format_version) << "\""
                          << ",\"claimIdentity\":\"" << json_escape(art.claim_identity) << "\""
                          << ",\"formalProposition\":\"" << json_escape(art.formal_proposition) << "\""
                          << ",\"sourcePath\":\"" << json_escape(art.source_path) << "\""
                          << ",\"sourceSha256\":\"" << art.source_sha256 << "\""
                          << ",\"semanticVersion\":\"" << json_escape(art.semantic_version) << "\""
                          << ",\"proofCalculus\":\"" << json_escape(art.proof_calculus) << "\""
                          << ",\"checkerIdentity\":\"" << json_escape(art.checker_identity) << "\""
                          << ",\"verificationPolicy\":\"" << json_escape(art.verification_policy) << "\""
                          << ",\"signaturePresent\":" << (!art.ed25519_signature_hex.empty() ? "true" : "false")
                          << ",\"dependencyCount\":" << art.dependencies.size() << "}\n";
            } else {
                std::cout << "ACERT Envelope Inspection:\n"
                          << "  Format version:       " << art.format_version << "\n"
                          << "  Claim identity:       " << art.claim_identity << "\n"
                          << "  Formal proposition:   " << art.formal_proposition << "\n"
                          << "  Source artifact:      " << art.source_path << " (" << art.source_sha256 << ")\n"
                          << "  Semantics version:    " << art.semantic_version << "\n"
                          << "  Proof calculus:       " << art.proof_calculus << "\n"
                          << "  Checker identity:     " << art.checker_identity << "\n"
                          << "  Verification policy:  " << art.verification_policy << "\n"
                          << "  SovereignSig present: " << (!art.ed25519_signature_hex.empty() ? "YES" : "NO") << "\n";
            }
            return 0;
        }
        if (cmd == "assumptions") {
            if (want_json) {
                std::cout << "{\"ok\":true,\"claimIdentity\":\"" << json_escape(art.claim_identity) << "\""
                          << ",\"axisQVerdict\":" << art.axis_q_verdict
                          << ",\"assumptions\":\"" << json_escape(art.assumptions_summary) << "\""
                          << ",\"coverageLimitations\":\"" << json_escape(art.coverage_limitations) << "\"}\n";
            } else {
                std::cout << "Claim:                " << art.claim_identity << "\n"
                          << "Axis Q non-vacuity:   " << verdict_name(art.axis_q_verdict) << "\n"
                          << "Assumptions:          " << art.assumptions_summary << "\n"
                          << "Coverage limitations: " << art.coverage_limitations << "\n";
            }
            return 0;
        }
        if (cmd == "dependencies") {
            if (want_json) {
                std::cout << "{\"ok\":true,\"claimIdentity\":\"" << json_escape(art.claim_identity) << "\""
                          << ",\"hasCompositionalBound\":" << (art.has_compositional_dep_bound ? "true" : "false")
                          << ",\"dependencyCount\":" << art.dependencies.size() << ",\"dependencies\":[";
                for (size_t i = 0; i < art.dependencies.size(); ++i) {
                    if (i > 0) std::cout << ",";
                    std::cout << "{\"lemmaClaimId\":\"" << json_escape(art.dependencies[i].lemma_claim_id) << "\""
                              << ",\"acertSha256\":\"" << art.dependencies[i].lemma_acert_sha256 << "\""
                              << ",\"guaranteedLower\":" << art.dependencies[i].guaranteed_lower_bound
                              << ",\"guaranteedUpper\":" << art.dependencies[i].guaranteed_upper_bound << "}";
                }
                std::cout << "]}\n";
            } else {
                std::cout << "Claim: " << art.claim_identity << " | Dependencies: " << art.dependencies.size() << "\n";
                for (const auto& d : art.dependencies) {
                    std::cout << "  - " << d.lemma_claim_id << " [" << d.guaranteed_lower_bound
                              << ", " << d.guaranteed_upper_bound << "] sha256=" << d.lemma_acert_sha256 << "\n";
                }
            }
            return 0;
        }
    }

    if ((cmd == "verify" || cmd == "passport") && argc >= 3) {
        const std::filesystem::path in_file = argv[2];
        std::string against_src_path;
        std::string against_src_sha;
        std::string locked_spec_path;
        std::string expected_spec_sha;
        std::string svg_out_path;
        std::unordered_set<std::string> revoked;
        bool require_sig = false;
        bool exec_checkers = false;

        for (int i = 3; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--against-source" && i + 1 < argc) {
                against_src_path = argv[++i];
                against_src_sha = sha256_file_hex(against_src_path);
            } else if (a == "--spec" && i + 1 < argc) {
                locked_spec_path = argv[++i];
            } else if (a == "--expected-spec-sha256" && i + 1 < argc) {
                expected_spec_sha = argv[++i];
            } else if (a == "--revoke-checker" && i + 1 < argc) {
                revoked.insert(argv[++i]);
            } else if (a == "--require-signature") {
                require_sig = true;
            } else if (a == "--exec-checkers") {
                exec_checkers = true;
            } else if (a == "--svg" && i + 1 < argc) {
                svg_out_path = argv[++i];
            }
        }

        PortableAcertArtifact art{};
        std::string err;
        if (!load_acert_from_disk(in_file, art, err)) {
            std::cout << "{\"ok\":false,\"verdict\":-9731,\"detail\":\"" << json_escape(err) << "\"}\n";
            return 1;
        }
        auto rep = AegisCertPortableEnvelope::verify_acert_offline(art, revoked, against_src_sha, require_sig);
        if (exec_checkers && rep.overall_verdict == 1 && art.proof_calculus == "TSEITIN_LRAT_RUP_V1") {
            // AL-DEV-855 (P0-A5): Actually invoke independent CakeML cake_lpr on the artifact CNF + LRAT!
            const std::string cnf_p = "/tmp/aegiscert_exec_" + std::to_string(static_cast<long>(::getpid())) + ".cnf";
            const std::string lrat_p = "/tmp/aegiscert_exec_" + std::to_string(static_cast<long>(::getpid())) + ".lrat";
            { std::ofstream(cnf_p, std::ios::binary) << art.dimacs_cnf_text; }
            { std::ofstream(lrat_p, std::ios::binary) << art.ascii_lrat_text; }
            std::string cake_bin;
            if (const char* env_dir = std::getenv("AEGIS_CHECKER_BIN_DIR"); env_dir && env_dir[0] != '\0') {
                const std::string cand = std::string(env_dir) + "/cake_lpr";
                if (::access(cand.c_str(), X_OK) == 0) cake_bin = cand;
            }
            if (cake_bin.empty()) {
                if (const char* home = std::getenv("HOME"); home && home[0] != '\0') {
                    const std::string local_cake = std::string(home) + "/.local/bin/cake_lpr";
                    if (::access(local_cake.c_str(), X_OK) == 0) cake_bin = local_cake;
                }
            }
            if (cake_bin.empty()) {
                if (const char* path_env = std::getenv("PATH"); path_env && path_env[0] != '\0') {
                    std::istringstream piss(path_env);
                    std::string pdir;
                    while (std::getline(piss, pdir, ':')) {
                        if (pdir.empty()) continue;
                        const std::string cand = pdir + "/cake_lpr";
                        if (::access(cand.c_str(), X_OK) == 0) {
                            cake_bin = cand;
                            break;
                        }
                    }
                }
            }
            if (cake_bin.empty() && ::access("/usr/local/bin/cake_lpr", X_OK) == 0) {
                cake_bin = "/usr/local/bin/cake_lpr";
            }
            bool ext_ok = false;
            if (!cake_bin.empty()) {
                int pfd[2]{-1, -1};
                if (::pipe(pfd) == 0) {
                    const pid_t pid = ::fork();
                    if (pid == 0) {
                        ::close(pfd[0]);
                        ::dup2(pfd[1], STDOUT_FILENO);
                        ::dup2(pfd[1], STDERR_FILENO);
                        ::close(pfd[1]);
                        ::execl(cake_bin.c_str(), "cake_lpr", cnf_p.c_str(), lrat_p.c_str(), static_cast<char*>(nullptr));
                        ::_exit(127);
                    }
                    ::close(pfd[1]);
                    std::string cake_out;
                    char cbuf[256];
                    ssize_t cn = 0;
                    while ((cn = ::read(pfd[0], cbuf, sizeof(cbuf))) > 0) cake_out.append(cbuf, static_cast<size_t>(cn));
                    ::close(pfd[0]);
                    if (pid > 0) {
                        int st = 0;
                        ::waitpid(pid, &st, 0);
                        ext_ok = (WIFEXITED(st) && WEXITSTATUS(st) == 0 &&
                                  cake_out.find("VERIFIED UNSAT") != std::string::npos);
                    }
                }
            }
            ::unlink(cnf_p.c_str());
            ::unlink(lrat_p.c_str());
            if (!ext_ok) {
                rep.mathematical_verdict = -9710;
                rep.overall_verdict = -9710;
                rep.detail = "Independent CakeML cake_lpr re-verification failed or checker unavailable (--exec-checkers)";
            } else {
                art.cake_lpr_externally_checked = true;
            }
        }

        if (cmd == "passport") {
            auto pass = AegisCertAssurancePassport::generate_passport(art, rep);
            bool has_spec_readback = false;
            bool spec_fidelity_ok = true;
            std::string locked_spec_sha;
            Aegis::Cert::SpecReadback::SpecReadbackReport spec_rb{};
            if (!locked_spec_path.empty()) {
                std::string spec_bytes;
                if (!read_entire_file_bytes(locked_spec_path, spec_bytes) || spec_bytes.empty()) {
                    spec_fidelity_ok = false;
                    pass.passport_status = "WITHDRAWN_LOCKED_SPEC_UNREADABLE";
                } else {
                    has_spec_readback = true;
                    spec_rb = Aegis::Cert::SpecReadback::generate_spec_readback_bytes(spec_bytes);
                    locked_spec_sha = spec_rb.file_sha256;
                    if (!expected_spec_sha.empty() &&
                        Aegis::Cert::SpecReadback::sr_to_lower(expected_spec_sha) != locked_spec_sha) {
                        spec_fidelity_ok = false;
                        pass.passport_status = "WITHDRAWN_LOCKED_SPEC_MISMATCH";
                    } else if (!against_src_path.empty()) {
                        std::string impl_bytes;
                        if (!read_entire_file_bytes(against_src_path, impl_bytes) || impl_bytes.empty()) {
                            spec_fidelity_ok = false;
                            pass.passport_status = "WITHDRAWN_LOCKED_SPEC_DRIFT";
                        } else {
                            const auto chk = Aegis::Cert::SpecReadback::check_locked_spec_bytes(
                                spec_bytes, impl_bytes, expected_spec_sha
                            );
                            if (!chk.ok) {
                                spec_fidelity_ok = false;
                                pass.passport_status = "WITHDRAWN_LOCKED_SPEC_DRIFT";
                            }
                        }
                    }
                }
            }
            if (!svg_out_path.empty()) {
                std::ofstream sf(svg_out_path, std::ios::binary);
                sf << AegisCertAssurancePassport::render_passport_svg(pass);
            }
            std::cout << "{\"ok\":" << ((pass.passport_status == "ACTIVE_VERIFIED" && spec_fidelity_ok) ? "true" : "false")
                      << ",\"passportStatus\":\"" << pass.passport_status << "\""
                      << ",\"claimIdentity\":\"" << json_escape(pass.claim_identity) << "\""
                      << ",\"sourceSha256\":\"" << pass.source_sha256 << "\""
                      << ",\"signatureStatus\":\"" << pass.signature_status << "\""
                      << ",\"paidThirdPartyHumanAudit\":\"" << pass.paid_third_party_human_audit << "\""
                      << ",\"externalOrgCertification\":\"" << pass.external_org_certification << "\""
                      << ",\"ruleSoundness\":\"" << pass.correspondence.rule_soundness_status << "\""
                      << ",\"nativeChecker\":\"" << pass.correspondence.native_cpp20_status << "\""
                      << ",\"nativeEquivalenceProof\":\"" << pass.correspondence.native_cpp20_equivalence_proof << "\"";
            if (!locked_spec_path.empty()) {
                std::cout << ",\"lockedSpecSha256\":\"" << json_escape(locked_spec_sha) << "\""
                          << ",\"lockedSpecVerified\":" << (spec_fidelity_ok ? "true" : "false");
                if (has_spec_readback) {
                    std::cout << ",\"lockedSpecReadback\":"
                              << Aegis::Cert::SpecReadback::serialize_spec_readback_json(spec_rb);
                }
            }
            std::cout << ",\"permissibleCredentials\":[";
            for (size_t i = 0; i < pass.permissible_credentials.size(); ++i) {
                if (i > 0) std::cout << ",";
                std::cout << "\"" << json_escape(pass.permissible_credentials[i]) << "\"";
            }
            std::cout << "]}\n";
            return (pass.passport_status == "ACTIVE_VERIFIED" && spec_fidelity_ok) ? 0 : 1;
        }

        if (want_json) {
            std::cout << format_verify_verdict_json(art, rep) << "\n";
        } else {
            std::cout << "Mathematical certificate: " << (rep.mathematical_verdict == 1 ? "VALID" : verdict_name(rep.mathematical_verdict)) << "\n"
                      << "Translation evidence:     " << (rep.translation_verdict == 1 ? "VALID" : verdict_name(rep.translation_verdict)) << "\n"
                      << "Source identity:          " << rep.source_identity_status << "\n"
                      << "Dependency evidence:      " << (rep.dependency_verdict == 1 ? "VALID" : verdict_name(rep.dependency_verdict)) << "\n"
                      << "Cryptographic signature:  " << rep.signature_status << "\n"
                      << "Network required:         NO\n"
                      << "Overall verdict:          " << verdict_name(rep.overall_verdict) << " (" << rep.overall_verdict << ")\n";
        }
        return (rep.overall_verdict == 1) ? 0 : 1;
    }

    if (cmd == "blast-radius" && argc >= 3) {
        const std::filesystem::path dir = argv[2];
        std::string comp_checker;
        for (int i = 3; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--compromised-checker" && i + 1 < argc) comp_checker = argv[++i];
        }
        const auto hits = AegisCertPortableEnvelope::scan_revocation_blast_radius(dir, comp_checker);
        std::cout << "{\"ok\":true,\"compromisedChecker\":\"" << json_escape(comp_checker)
                  << "\",\"affectedCount\":" << hits.size() << ",\"affectedArtifacts\":[";
        for (size_t i = 0; i < hits.size(); ++i) {
            if (i > 0) std::cout << ",";
            std::cout << "\"" << json_escape(hits[i]) << "\"";
        }
        std::cout << "]}\n";
        return 0;
    }

    if (cmd == "verify-json-verdict") {
        std::string raw_json, json_file, exp_claim, exp_checker, auth_pub;
        bool has_raw = false;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--json-string" && i + 1 < argc) {
                raw_json = argv[++i];
                has_raw = true;
            } else if (a == "--json-file" && i + 1 < argc) {
                json_file = argv[++i];
            } else if (a == "--expected-claim" && i + 1 < argc) {
                exp_claim = argv[++i];
            } else if (a == "--expected-checker" && i + 1 < argc) {
                exp_checker = argv[++i];
            } else if (a == "--authorized-pubkey" && i + 1 < argc) {
                auth_pub = argv[++i];
            }
        }
        if (!has_raw) {
            if (json_file.empty() || !read_entire_file_bytes(json_file, raw_json)) {
                std::cout << "{\"ok\":false,\"verdict\":-9741,\"error\":\"Cannot read --json-file or missing --json-string\"}\n";
                return 1;
            }
        }
        std::string err;
        if (!validate_strict_acert_verdict_json(raw_json, exp_claim, exp_checker, auth_pub, err)) {
            std::cout << "{\"ok\":false,\"verdict\":-9741,\"error\":\"" << json_escape(err) << "\"}\n";
            return 1;
        }
        std::cout << "{\"ok\":true,\"verdict\":1,\"verdictName\":\"STRUCTURED_JSON_VERDICT_VALID\"}\n";
        return 0;
    }

    if (cmd == "verify-release-gate") {
        std::string repo_root = ".";
        std::string base_sha, candidate_sha, manifest_arg, auth_pub, exp_checker;
        std::string receipt_arg, auth_rcpt_spki;
        std::vector<std::string> required_execs;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--repo-root" && i + 1 < argc) repo_root = argv[++i];
            else if (a == "--base-sha" && i + 1 < argc) base_sha = argv[++i];
            else if (a == "--candidate-sha" && i + 1 < argc) candidate_sha = argv[++i];
            else if (a == "--manifest" && i + 1 < argc) manifest_arg = argv[++i];
            else if (a == "--authorized-pubkey" && i + 1 < argc) auth_pub = argv[++i];
            else if (a == "--expected-checker" && i + 1 < argc) exp_checker = argv[++i];
            else if (a == "--receipt" && i + 1 < argc) receipt_arg = argv[++i];
            else if (a == "--authorized-receipt-spki" && i + 1 < argc) auth_rcpt_spki = argv[++i];
            else if (a == "--require-executable" && i + 1 < argc) required_execs.push_back(argv[++i]);
        }

        auto fail_gate = [](int code, const std::string& msg) -> int {
            std::cout << "{\"ok\":false,\"verdict\":" << code
                      << ",\"error\":\"" << json_escape(msg) << "\"}\n";
            return 1;
        };

        if (!is_lower_hex_exact(base_sha, 40) || !is_lower_hex_exact(candidate_sha, 40)) {
            return fail_gate(-9742, "--base-sha and --candidate-sha must be immutable 40-char lowercase hex commit SHAs (symbolic branch refs rejected)");
        }
        if (!is_lower_hex_exact(auth_pub, 64)) {
            return fail_gate(-9742, "--authorized-pubkey must be an exact 64-char lowercase hex Ed25519 public key");
        }
        if (exp_checker.empty() || manifest_arg.empty()) {
            return fail_gate(-9742, "--expected-checker and --manifest are required");
        }

        std::error_code ec;
        const std::filesystem::path root_canon = std::filesystem::weakly_canonical(repo_root, ec);
        if (ec || !std::filesystem::exists(root_canon)) {
            return fail_gate(-9742, "Invalid --repo-root directory");
        }

        // 1. Verify HEAD == candidate_sha, base_sha commit existence, and merge-base ancestry
        const auto head_rev = run_git_execvp_capture(root_canon.string(), {"rev-parse", "HEAD"});
        if (!head_rev.spawned || head_rev.exit_code != 0 || trim_ascii_ws(head_rev.stdout_bytes) != candidate_sha) {
            return fail_gate(-9743, "Repository HEAD does not match pinned --candidate-sha");
        }
        const auto base_rev = run_git_execvp_capture(root_canon.string(), {"rev-parse", "--verify", base_sha + "^{commit}"});
        if (!base_rev.spawned || base_rev.exit_code != 0 || trim_ascii_ws(base_rev.stdout_bytes) != base_sha) {
            return fail_gate(-9743, "Pinned --base-sha is not a valid commit object");
        }
        const auto anc_chk = run_git_execvp_capture(root_canon.string(), {"merge-base", "--is-ancestor", base_sha, candidate_sha});
        if (!anc_chk.spawned || anc_chk.exit_code != 0) {
            return fail_gate(-9743, "Pinned --base-sha is not an ancestor of --candidate-sha");
        }

        // 2. Verify clean tracked source/certificate tree (ignoring only post-commit audit_receipts)
        const auto st_chk = run_git_execvp_capture(root_canon.string(), {"status", "--porcelain", "-z", "--untracked-files=no"});
        if (!st_chk.spawned || st_chk.exit_code != 0) {
            return fail_gate(-9744, "git status check failed");
        }
        {
            size_t pos = 0;
            while (pos < st_chk.stdout_bytes.size()) {
                const size_t nul = st_chk.stdout_bytes.find('\0', pos);
                const std::string entry = (nul == std::string::npos)
                    ? st_chk.stdout_bytes.substr(pos)
                    : st_chk.stdout_bytes.substr(pos, nul - pos);
                pos = (nul == std::string::npos) ? st_chk.stdout_bytes.size() : (nul + 1);
                if (entry.size() < 4) continue;
                const char x = entry[0];
                const std::string relp = entry.substr(3);
                if ((x == 'R' || x == 'C') && pos < st_chk.stdout_bytes.size()) {
                    const size_t nul2 = st_chk.stdout_bytes.find('\0', pos);
                    pos = (nul2 == std::string::npos) ? st_chk.stdout_bytes.size() : (nul2 + 1);
                }
                if (relp.rfind("artifacts/audit_receipts/", 0) != 0) {
                    return fail_gate(-9744, "Dirty tracked file outside audit_receipts violates immutable candidate verification: " + relp);
                }
            }
        }

        // 3. Load manifest and verify commit-pinned manifest blob when located inside repo_root
        std::filesystem::path manifest_path(manifest_arg);
        if (manifest_path.is_relative()) manifest_path = root_canon / manifest_path;
        manifest_path = std::filesystem::weakly_canonical(manifest_path, ec);
        std::string manifest_text;
        if (ec || !read_entire_file_bytes(manifest_path, manifest_text)) {
            return fail_gate(-9745, "Cannot read --manifest file");
        }
        const std::string root_prefix = root_canon.generic_string() + "/";
        const std::string manifest_generic = manifest_path.generic_string();
        if (manifest_generic.rfind(root_prefix, 0) == 0) {
            const std::string rel_manifest = manifest_generic.substr(root_prefix.size());
            const auto cat_man = run_git_execvp_capture(root_canon.string(), {"cat-file", "blob", candidate_sha + ":" + rel_manifest});
            if (!cat_man.spawned || cat_man.exit_code != 0 || cat_man.stdout_bytes != manifest_text) {
                return fail_gate(-9745, "In-repo release manifest is not committed byte-for-byte in --candidate-sha");
            }
        }
        std::vector<ReleaseManifestRow> rows;
        std::string parse_err;
        if (!parse_release_manifest_text(manifest_text, rows, parse_err)) {
            return fail_gate(-9745, parse_err);
        }
        const std::string manifest_sha256 = sha256_hex(manifest_text);

        // 4. Query git diff -z <base-sha> <candidate-sha> -- *.acert and enforce exact path-vector equality
        const auto diff_chk = run_git_execvp_capture(
            root_canon.string(),
            {"diff", "--name-only", "-z", base_sha, candidate_sha, "--", "*.acert"}
        );
        if (!diff_chk.spawned || diff_chk.exit_code != 0) {
            return fail_gate(-9745, "git diff for *.acert failed");
        }
        std::vector<std::string> diff_paths;
        {
            size_t pos = 0;
            while (pos < diff_chk.stdout_bytes.size()) {
                const size_t nul = diff_chk.stdout_bytes.find('\0', pos);
                if (nul == std::string::npos) break;
                if (nul > pos) diff_paths.push_back(diff_chk.stdout_bytes.substr(pos, nul - pos));
                pos = nul + 1;
            }
        }
        std::sort(diff_paths.begin(), diff_paths.end());
        std::vector<std::string> manifest_paths;
        manifest_paths.reserve(rows.size());
        for (const auto& r : rows) manifest_paths.push_back(r.rel_acert_path);
        if (diff_paths != manifest_paths) {
            return fail_gate(-9745, "Certificate manifest paths do not match exact git diff <base-sha>..<candidate-sha> *.acert set");
        }

        // 5. Verify each bundle against commit-pinned blobs, disk files, signer/checker allowlist, and strict JSON AST
        std::ostringstream agg_stream;
        agg_stream << base_sha << "|" << candidate_sha << "|" << manifest_sha256
                   << "|" << auth_pub << "|" << exp_checker;

        for (const auto& r : rows) {
            const std::string rel_rs = r.rel_acert_path.substr(0, r.rel_acert_path.size() - 6) + ".rs";
            const auto blob_acert = run_git_execvp_capture(root_canon.string(), {"cat-file", "blob", candidate_sha + ":" + r.rel_acert_path});
            const auto blob_rs = run_git_execvp_capture(root_canon.string(), {"cat-file", "blob", candidate_sha + ":" + rel_rs});
            if (!blob_acert.spawned || blob_acert.exit_code != 0 || !blob_rs.spawned || blob_rs.exit_code != 0) {
                return fail_gate(-9746, "Missing committed .acert or .rs blob in --candidate-sha for " + r.rel_acert_path);
            }
            std::string disk_acert, disk_rs;
            if (!read_entire_file_bytes(root_canon / r.rel_acert_path, disk_acert) ||
                !read_entire_file_bytes(root_canon / rel_rs, disk_rs)) {
                return fail_gate(-9746, "Missing working-tree .acert or .rs file for " + r.rel_acert_path);
            }
            const std::string acert_sha = sha256_hex(blob_acert.stdout_bytes);
            const std::string rs_sha = sha256_hex(blob_rs.stdout_bytes);
            if (acert_sha != r.expected_acert_sha256 || sha256_hex(disk_acert) != r.expected_acert_sha256) {
                return fail_gate(-9746, "Committed or on-disk .acert SHA-256 mismatch for " + r.rel_acert_path);
            }
            if (rs_sha != r.expected_rs_sha256 || sha256_hex(disk_rs) != r.expected_rs_sha256) {
                return fail_gate(-9746, "Committed or on-disk .rs SHA-256 mismatch for " + rel_rs);
            }

            PortableAcertArtifact art{};
            if (!AegisCertPortableEnvelope::parse_acert_file_text(blob_acert.stdout_bytes, art)) {
                return fail_gate(-9747, "Malformed .acert envelope for " + r.rel_acert_path);
            }
            if (art.format_version != "aegiscert-acert-v1" ||
                art.claim_identity != r.expected_claim_id ||
                art.source_sha256 != r.expected_rs_sha256 ||
                art.checker_identity != exp_checker ||
                art.signer_pubkey_hex != auth_pub) {
                return fail_gate(-9747, "Envelope metadata/checker/signer mismatch for " + r.rel_acert_path);
            }

            const auto rep = AegisCertPortableEnvelope::verify_acert_offline(art, {}, r.expected_rs_sha256, true);
            const std::string vjson = format_verify_verdict_json(art, rep);
            std::string json_err;
            if (!validate_strict_acert_verdict_json(vjson, r.expected_claim_id, exp_checker, auth_pub, json_err)) {
                return fail_gate(-9748, "Structured verdict check failed for " + r.rel_acert_path + ": " + json_err);
            }
            agg_stream << "\n" << r.rel_acert_path << ":" << acert_sha << ":" << rs_sha;
        }

        // 6. Optional signed qualification receipt & on-disk ELF executable SHA-256 binding gate
        bool receipt_verified = false;
        std::string verified_receipt_id;
        std::string verified_receipt_seal;
        size_t verified_executables_count = 0;

        if (!receipt_arg.empty() || !auth_rcpt_spki.empty() || !required_execs.empty()) {
            if (receipt_arg.empty() || !is_lower_hex_exact(auth_rcpt_spki, 88)) {
                return fail_gate(-9749, "--receipt and 88-char lowercase hex --authorized-receipt-spki are both required when verifying receipt-bound executables");
            }
            std::filesystem::path rcpt_path(receipt_arg);
            if (rcpt_path.is_relative()) rcpt_path = root_canon / rcpt_path;
            std::string raw_rcpt;
            std::string rcpt_err;
            if (!aegis::sys::read_file_bounded_nofollow(rcpt_path, 16u * 1024u * 1024u, raw_rcpt, &rcpt_err)) {
                return fail_gate(-9749, "Cannot read --receipt file: " + rcpt_err);
            }
            if (!aegis::sys::verify_audit_receipt_json(raw_rcpt, &rcpt_err)) {
                return fail_gate(-9749, "Signed qualification receipt cryptographic verification failed: " + rcpt_err);
            }
            aegis::sys::JsonValue rcpt_doc;
            if (!aegis::sys::parse_json_strict(raw_rcpt, rcpt_doc, &rcpt_err) ||
                rcpt_doc.type != aegis::sys::JsonValue::Type::Obj) {
                return fail_gate(-9749, "Malformed signed qualification receipt JSON");
            }
            const std::string got_spki = rcpt_doc.get_str("public_key_spki_hex");
            if (!aegis::sys::constant_time_hex_equals(got_spki, auth_rcpt_spki)) {
                return fail_gate(-9749, "Receipt SPKI public key does not match --authorized-receipt-spki");
            }
            const aegis::sys::JsonValue* git_node = rcpt_doc.find("git");
            const std::string rcpt_commit = git_node ? git_node->get_str("commit") : "";
            if (rcpt_commit != candidate_sha) {
                return fail_gate(-9749, "Signed receipt git.commit does not match exact --candidate-sha");
            }
            const aegis::sys::JsonValue* exec_node = rcpt_doc.find("executable_artifacts");
            if (exec_node == nullptr || exec_node->type != aegis::sys::JsonValue::Type::Obj ||
                exec_node->objVal.empty()) {
                return fail_gate(-9749, "Signed receipt is missing non-empty executable_artifacts map");
            }

            std::map<std::string, std::string> signed_exec_map;
            for (const auto& kv : exec_node->objVal) {
                if (kv.second.type != aegis::sys::JsonValue::Type::Str ||
                    !is_lower_hex_exact(kv.second.strVal, 64)) {
                    return fail_gate(-9749, "Invalid SHA-256 digest in receipt executable_artifacts for " + kv.first);
                }
                if (kv.first.empty() || kv.first[0] == '/' || kv.first.find("..") != std::string::npos) {
                    return fail_gate(-9749, "Invalid relative path in receipt executable_artifacts: " + kv.first);
                }
                signed_exec_map.emplace(kv.first, kv.second.strVal);
            }

            for (const auto& req_rel : required_execs) {
                if (signed_exec_map.find(req_rel) == signed_exec_map.end()) {
                    return fail_gate(-9749, "Required executable missing from signed receipt executable_artifacts: " + req_rel);
                }
            }

            for (const auto& kv : signed_exec_map) {
                const std::filesystem::path bin_p = root_canon / kv.first;
                std::error_code bec;
                if (std::filesystem::is_symlink(bin_p, bec) || !std::filesystem::is_regular_file(bin_p, bec)) {
                    return fail_gate(-9749, "Executable in signed receipt missing or symlinked on disk: " + kv.first);
                }
                std::string bin_bytes;
                std::string b_err;
                if (!aegis::sys::read_file_bounded_nofollow(bin_p, 128u * 1024u * 1024u, bin_bytes, &b_err)) {
                    return fail_gate(-9749, "Cannot read executable on disk (" + kv.first + "): " + b_err);
                }
                if (bin_bytes.size() < 4 ||
                    static_cast<unsigned char>(bin_bytes[0]) != 0x7Fu ||
                    bin_bytes[1] != 'E' || bin_bytes[2] != 'L' || bin_bytes[3] != 'F') {
                    return fail_gate(-9749, "Executable on disk lacks ELF magic header: " + kv.first);
                }
                const std::string live_sha = sha256_hex(bin_bytes);
                if (!aegis::sys::constant_time_hex_equals(live_sha, kv.second)) {
                    return fail_gate(-9749, "Executable SHA-256 on disk does not match signed receipt for " + kv.first);
                }
                agg_stream << "\nEXEC:" << kv.first << ":" << live_sha;
                ++verified_executables_count;
            }

            receipt_verified = true;
            verified_receipt_id = rcpt_doc.get_str("receipt_id");
            verified_receipt_seal = !rcpt_doc.get_str("cryptographic_seal_sha256").empty()
                ? rcpt_doc.get_str("cryptographic_seal_sha256")
                : rcpt_doc.get_str("sha256_hash");
            agg_stream << "\nRECEIPT:" << verified_receipt_id << ":" << verified_receipt_seal;
        }

        const std::string agg_sha = sha256_hex(agg_stream.str());
        std::cout << "{\"ok\":true,\"verdict\":1,\"verdictName\":\"RELEASE_MANIFEST_VERIFIED\""
                  << ",\"baseSha\":\"" << base_sha << "\""
                  << ",\"candidateSha\":\"" << candidate_sha << "\""
                  << ",\"manifestSha256\":\"" << manifest_sha256 << "\""
                  << ",\"authorizedPubkey\":\"" << auth_pub << "\""
                  << ",\"expectedChecker\":\"" << json_escape(exp_checker) << "\""
                  << ",\"verifiedBundles\":" << rows.size()
                  << ",\"receiptVerified\":" << (receipt_verified ? "true" : "false")
                  << ",\"receiptId\":\"" << json_escape(verified_receipt_id) << "\""
                  << ",\"receiptSealSha256\":\"" << json_escape(verified_receipt_seal) << "\""
                  << ",\"verifiedExecutables\":" << verified_executables_count
                  << ",\"aggregateEvidenceSha256\":\"" << agg_sha << "\""
                  << ",\"networkRequired\":false}\n";
        return 0;
    }

    if (cmd == "verify-raw") {
        std::string cnf_path, lrat_path, vipr_path, mm_path, mm_thm;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--cnf" && i + 1 < argc) cnf_path = argv[++i];
            else if (a == "--lrat" && i + 1 < argc) lrat_path = argv[++i];
            else if (a == "--vipr" && i + 1 < argc) vipr_path = argv[++i];
            else if (a == "--mm" && i + 1 < argc) mm_path = argv[++i];
            else if ((a == "--theorem" || a == "--label") && i + 1 < argc) mm_thm = argv[++i];
        }
        if (!cnf_path.empty() && !lrat_path.empty()) {
            std::string cnf_txt, lrat_txt;
            if (!read_entire_file_bytes(cnf_path, cnf_txt) || !read_entire_file_bytes(lrat_path, lrat_txt)) {
                std::cout << "{\"ok\":false,\"mode\":\"RAW_DIMACS_LRAT\",\"verdict\":-9731,\"detail\":\"Cannot read CNF or LRAT input file\"}\n";
                return 1;
            }
            std::vector<CnfClause> clauses;
            std::vector<LratStep> steps;
            const bool parsed = AegisCertLratAndTranslationVerifier::parse_dimacs_cnf(cnf_txt, clauses) &&
                                AegisCertLratAndTranslationVerifier::parse_ascii_lrat(lrat_txt, steps);
            const bool ok = parsed && AegisCertLratAndTranslationVerifier::verify_lrat_certificate(clauses, steps);
            const int verdict = ok ? 1 : -9710;
            std::cout << "{\"ok\":" << (ok ? "true" : "false")
                      << ",\"mode\":\"RAW_DIMACS_LRAT\""
                      << ",\"clauses\":" << clauses.size()
                      << ",\"steps\":" << steps.size()
                      << ",\"cnfSha256\":\"" << sha256_hex(cnf_txt) << "\""
                      << ",\"lratSha256\":\"" << sha256_hex(lrat_txt) << "\""
                      << ",\"verdict\":" << verdict
                      << ",\"verdictName\":\"" << verdict_name(verdict) << "\""
                      << ",\"networkRequired\":false}\n";
            return ok ? 0 : 1;
        }
        if (!vipr_path.empty()) {
            std::string vipr_txt;
            if (!read_entire_file_bytes(vipr_path, vipr_txt)) {
                std::cout << "{\"ok\":false,\"mode\":\"RAW_VIPR_1_0\",\"verdict\":-9731,\"detail\":\"Cannot read VIPR file\"}\n";
                return 1;
            }
            const auto vr = Aegis::Cert::RawAndDsse::verify_raw_vipr_text(vipr_txt);
            const int verdict = vr.ok ? 1 : -9710;
            std::cout << "{\"ok\":" << (vr.ok ? "true" : "false")
                      << ",\"mode\":\"RAW_VIPR_1_0\""
                      << ",\"vars\":" << vr.vars
                      << ",\"constraints\":" << vr.constraints
                      << ",\"derivations\":" << vr.derivations
                      << ",\"viprSha256\":\"" << sha256_hex(vipr_txt) << "\""
                      << ",\"verdict\":" << verdict
                      << ",\"verdictName\":\"" << verdict_name(verdict) << "\""
                      << ",\"detail\":\"" << json_escape(vr.detail) << "\""
                      << ",\"networkRequired\":false}\n";
            return vr.ok ? 0 : 1;
        }
        if (!mm_path.empty()) {
            std::string mm_txt;
            if (!read_entire_file_bytes(mm_path, mm_txt)) {
                std::cout << "{\"ok\":false,\"mode\":\"RAW_METAMATH_MM\",\"verdict\":-9731,\"detail\":\"Cannot read Metamath .mm file\"}\n";
                return 1;
            }
            const int64_t v = AegisCertMetamathVerifier::verify_database(mm_txt, mm_thm);
            const bool ok = (v == 1);
            std::cout << "{\"ok\":" << (ok ? "true" : "false")
                      << ",\"mode\":\"RAW_METAMATH_MM\""
                      << ",\"requiredTheorem\":\"" << json_escape(mm_thm) << "\""
                      << ",\"mmSha256\":\"" << sha256_hex(mm_txt) << "\""
                      << ",\"verdict\":" << v
                      << ",\"verdictName\":\"" << verdict_name(static_cast<int>(v)) << "\""
                      << ",\"networkRequired\":false}\n";
            return ok ? 0 : 1;
        }
        std::cerr << "Usage: aegiscert verify-raw (--cnf <f.cnf> --lrat <f.lrat> | --vipr <f.vipr> | --mm <f.mm> [--theorem <lbl>]) [--json]\n";
        return 2;
    }

    if (cmd == "dsse-sign") {
        std::string payload_path, payload_type = "application/vnd.in-toto+json", seed_hex, keyid, out_path;
        bool use_demo_seed = false;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--payload" && i + 1 < argc) payload_path = argv[++i];
            else if (a == "--payload-type" && i + 1 < argc) payload_type = argv[++i];
            else if (a == "--seed-hex" && i + 1 < argc) seed_hex = argv[++i];
            else if (a == "--demo-seed") use_demo_seed = true;
            else if (a == "--keyid" && i + 1 < argc) keyid = argv[++i];
            else if (a == "--out" && i + 1 < argc) out_path = argv[++i];
        }
        if (payload_path.empty() || (seed_hex.empty() && !use_demo_seed)) {
            std::cerr << "Usage: aegiscert dsse-sign --payload <file> [--payload-type <mime>] (--seed-hex <hex64> | --demo-seed) [--keyid <id>] [--out <out.dsse.json>]\n";
            return 2;
        }
        std::string payload_bytes;
        if (!read_entire_file_bytes(payload_path, payload_bytes)) {
            std::cout << "{\"ok\":false,\"detail\":\"Cannot read payload file\"}\n";
            return 1;
        }
        std::array<unsigned char, 32> seed32{};
        if (use_demo_seed) {
            for (size_t k = 0; k < 32u; ++k) seed32[k] = static_cast<unsigned char>(0xD5u ^ k);
        } else {
            std::vector<unsigned char> sb;
            if (!Aegis::Cert::RawAndDsse::hex_to_bytes_strict(seed_hex, sb) || sb.size() != 32u) {
                std::cout << "{\"ok\":false,\"detail\":\"Invalid --seed-hex (expected 64 hex chars)\"}\n";
                return 1;
            }
            std::memcpy(seed32.data(), sb.data(), 32u);
        }
        Aegis::Cert::RawAndDsse::DsseEnvelope env{};
        std::string pub_hex, err;
        if (!Aegis::Cert::RawAndDsse::sign_dsse_ed25519(payload_type, payload_bytes, seed32, keyid, env, pub_hex, err)) {
            std::cout << "{\"ok\":false,\"detail\":\"" << json_escape(err) << "\"}\n";
            return 1;
        }
        const std::string env_json = Aegis::Cert::RawAndDsse::serialize_dsse_envelope_json(env);
        if (!out_path.empty()) {
            std::filesystem::path op(out_path);
            std::error_code ec;
            if (op.has_parent_path()) std::filesystem::create_directories(op.parent_path(), ec);
            std::ofstream ofs(op, std::ios::binary | std::ios::trunc);
            if (!ofs) {
                std::cout << "{\"ok\":false,\"detail\":\"Cannot write DSSE output file\"}\n";
                return 1;
            }
            ofs << env_json;
            std::cout << "{\"ok\":true,\"standard\":\"in-toto-DSSE-v1.0\""
                      << ",\"written\":\"" << json_escape(out_path) << "\""
                      << ",\"payloadType\":\"" << json_escape(payload_type) << "\""
                      << ",\"payloadSha256\":\"" << sha256_hex(payload_bytes) << "\""
                      << ",\"signerPubkeyHex\":\"" << pub_hex << "\""
                      << ",\"networkRequired\":false}\n";
        } else {
            std::cout << env_json;
        }
        return 0;
    }

    if (cmd == "dsse-verify" && argc >= 3) {
        std::string dsse_path;
        std::string pubkey_arg, exp_type, against_payload;
        int start_idx = 2;
        if (argv[2][0] != '-') {
            dsse_path = argv[2];
            start_idx = 3;
        }
        for (int i = start_idx; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--envelope" && i + 1 < argc) dsse_path = argv[++i];
            else if (a == "--pubkey" && i + 1 < argc) pubkey_arg = argv[++i];
            else if (a == "--expected-payload-type" && i + 1 < argc) exp_type = argv[++i];
            else if (a == "--against-payload" && i + 1 < argc) against_payload = argv[++i];
        }
        if (dsse_path.empty() || pubkey_arg.empty()) {
            std::cerr << "Usage: aegiscert dsse-verify [<file.dsse.json> | --envelope <file.dsse.json>] --pubkey <hex64|file> [--expected-payload-type <mime>] [--against-payload <file>]\n";
            return 2;
        }
        std::string pubkey_hex = pubkey_arg;
        if (pubkey_hex.size() != 64u) {
            std::string key_file_txt;
            if (read_entire_file_bytes(pubkey_arg, key_file_txt)) {
                pubkey_hex = trim_ascii_ws(key_file_txt);
            }
        }
        std::string env_txt;
        if (!read_entire_file_bytes(dsse_path, env_txt)) {
            std::cout << "{\"ok\":false,\"standard\":\"in-toto-DSSE-v1.0\",\"detail\":\"Cannot read DSSE file\"}\n";
            return 1;
        }
        std::string exp_sha;
        if (!against_payload.empty()) {
            exp_sha = sha256_file_hex(against_payload);
            if (exp_sha.empty()) {
                std::cout << "{\"ok\":false,\"standard\":\"in-toto-DSSE-v1.0\",\"detail\":\"Cannot read --against-payload file\"}\n";
                return 1;
            }
        }
        const auto rep = Aegis::Cert::RawAndDsse::verify_dsse_ed25519(env_txt, pubkey_hex, exp_type, exp_sha);
        std::cout << "{\"ok\":" << (rep.ok ? "true" : "false")
                  << ",\"standard\":\"in-toto-DSSE-v1.0\""
                  << ",\"payloadType\":\"" << json_escape(rep.payload_type) << "\""
                  << ",\"payloadSha256\":\"" << rep.payload_sha256 << "\""
                  << ",\"payloadBytes\":" << rep.payload_bytes_len
                  << ",\"signaturesChecked\":" << rep.signatures_checked
                  << ",\"matchedKeyid\":\"" << json_escape(rep.matched_keyid) << "\""
                  << ",\"detail\":\"" << json_escape(rep.detail) << "\""
                  << ",\"networkRequired\":false}\n";
        return rep.ok ? 0 : 1;
    }

    if (cmd == "verify-lean-audit") {
        std::string axioms_csv_path, statement_path, dsse_path, pubkey_arg;
        Aegis::Cert::LeanAudit::LeanAuditOptions opts{};
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--axioms-csv" && i + 1 < argc) axioms_csv_path = argv[++i];
            else if (a == "--statement-file" && i + 1 < argc) statement_path = argv[++i];
            else if (a == "--expected-sha256" && i + 1 < argc) opts.expected_statement_sha256 = argv[++i];
            else if (a == "--dsse" && i + 1 < argc) dsse_path = argv[++i];
            else if (a == "--pubkey" && i + 1 < argc) pubkey_arg = argv[++i];
            else if (a == "--expected-payload-type" && i + 1 < argc) opts.dsse_expected_payload_type = argv[++i];
            else if (a == "--allow-axiom" && i + 1 < argc) opts.extra_allowed_axioms.insert(argv[++i]);
            else if (a == "--zero-axioms") opts.use_default_standard_axioms = false;
            else if (a == "--forbid-sorry") opts.forbid_sorry_in_statement = true;
            else if (a == "--json") { /* JSON is canonical output */ }
        }
        if (axioms_csv_path.empty()) {
            std::cerr << "Usage: aegiscert verify-lean-audit --axioms-csv <file.csv> [--statement-file <Statements.lean> --expected-sha256 <hex64>] [--dsse <env.dsse.json> --pubkey <hex64|file>] [--allow-axiom <name>...] [--zero-axioms] [--forbid-sorry] [--json]\n";
            return 2;
        }
        std::string csv_bytes;
        if (!read_entire_file_bytes(axioms_csv_path, csv_bytes)) {
            std::cout << "{\"ok\":false,\"mode\":\"LEAN4_AXIOM_AND_SPEC_AUDIT_V1\",\"verdict\":-9731,\"detail\":\"Cannot read --axioms-csv file\",\"networkRequired\":false}\n";
            return 1;
        }
        std::string stmt_bytes;
        const std::string* stmt_ptr = nullptr;
        if (!statement_path.empty()) {
            if (!read_entire_file_bytes(statement_path, stmt_bytes)) {
                std::cout << "{\"ok\":false,\"mode\":\"LEAN4_AXIOM_AND_SPEC_AUDIT_V1\",\"verdict\":-9731,\"detail\":\"Cannot read --statement-file\",\"networkRequired\":false}\n";
                return 1;
            }
            stmt_ptr = &stmt_bytes;
        }
        std::string dsse_bytes;
        const std::string* dsse_ptr = nullptr;
        if (!dsse_path.empty()) {
            if (!read_entire_file_bytes(dsse_path, dsse_bytes)) {
                std::cout << "{\"ok\":false,\"mode\":\"LEAN4_AXIOM_AND_SPEC_AUDIT_V1\",\"verdict\":-9731,\"detail\":\"Cannot read --dsse file\",\"networkRequired\":false}\n";
                return 1;
            }
            dsse_ptr = &dsse_bytes;
            opts.require_dsse_binding = true;
            opts.dsse_pubkey_hex = pubkey_arg;
            if (opts.dsse_pubkey_hex.size() != 64u && !pubkey_arg.empty()) {
                std::string key_file_txt;
                if (read_entire_file_bytes(pubkey_arg, key_file_txt)) {
                    opts.dsse_pubkey_hex = trim_ascii_ws(key_file_txt);
                }
            }
        }
        const auto rep = Aegis::Cert::LeanAudit::verify_lean_audit(csv_bytes, stmt_ptr, dsse_ptr, opts);
        std::cout << Aegis::Cert::LeanAudit::serialize_lean_audit_json(rep) << "\n";
        return rep.ok ? 0 : 1;
    }

    if (cmd == "spec-readback") {
        std::string target_file;
        bool out_json = false;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--json") out_json = true;
            else if ((a == "--file" || a == "--spec") && i + 1 < argc) target_file = argv[++i];
            else if (!a.empty() && a[0] != '-' && target_file.empty()) target_file = a;
        }
        if (target_file.empty()) {
            std::cerr << "Usage: aegiscert spec-readback <file.aeg> [--json]\n";
            return 2;
        }
        std::string src_bytes;
        if (!read_entire_file_bytes(target_file, src_bytes)) {
            std::cout << "{\"ok\":false,\"mode\":\"LOCKED_SPEC_READBACK_V1\",\"verdict\":-9731,\"detail\":\"Cannot read spec file\",\"networkRequired\":false}\n";
            return 1;
        }
        const auto rep = Aegis::Cert::SpecReadback::generate_spec_readback_bytes(src_bytes);
        if (out_json) {
            std::cout << Aegis::Cert::SpecReadback::serialize_spec_readback_json(rep) << "\n";
        } else {
            std::cout << rep.plain_english_summary;
        }
        return rep.ok ? 0 : 1;
    }

    if (cmd == "check-locked-spec") {
        std::string spec_path, impl_path, expected_sha;
        for (int i = 2; i < argc; ++i) {
            const std::string a = argv[i];
            if (a == "--spec" && i + 1 < argc) spec_path = argv[++i];
            else if (a == "--impl" && i + 1 < argc) impl_path = argv[++i];
            else if (a == "--expected-spec-sha256" && i + 1 < argc) expected_sha = argv[++i];
            else if (a == "--json") {}
        }
        if (spec_path.empty() || impl_path.empty()) {
            std::cerr << "Usage: aegiscert check-locked-spec --spec <locked.aeg.spec> --impl <impl.aeg> [--expected-spec-sha256 <hex64>] [--json]\n";
            return 2;
        }
        std::string spec_bytes, impl_bytes;
        if (!read_entire_file_bytes(spec_path, spec_bytes) || !read_entire_file_bytes(impl_path, impl_bytes)) {
            std::cout << "{\"ok\":false,\"mode\":\"LOCKED_SPEC_READBACK_V1\",\"verdict\":-9731,\"detail\":\"Cannot read --spec or --impl file\",\"networkRequired\":false}\n";
            return 1;
        }
        const auto rep = Aegis::Cert::SpecReadback::check_locked_spec_bytes(spec_bytes, impl_bytes, expected_sha);
        std::cout << Aegis::Cert::SpecReadback::serialize_locked_spec_json(rep) << "\n";
        return rep.ok ? 0 : 1;
    }

    std::cerr << "Usage: aegiscert <verify|verify-raw|verify-lean-audit|spec-readback|check-locked-spec|dsse-sign|dsse-verify|inspect|assumptions|dependencies|capabilities|version|self-test|passport|pack-demo|blast-radius|verify-json-verdict|verify-release-gate> [options]\n";
    return 2;
}
