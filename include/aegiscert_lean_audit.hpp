// @doc_ref: DOC-117 | @work_order: AL-DEV-1035
// ==============================================================================
// AEGISCERT v1.1.0: OFFLINE LEAN 4 AXIOM-AUDIT & LOCKED-STATEMENT DSSE VERIFIER
//
// Lives strictly outside the frozen <1,000-LOC include/aegiscert_core_tcb.hpp so
// Rocq 9.1.1 soundness proofs and minimal zero-I/O TCB ceilings remain untouched.
//
// Defends against the AI "Definition-Fidelity" & Axiom-Injection failure modes:
//   1. Audits RFC 4180 Lean 4 axiom tables (compatible out-of-the-box with
//      `no,lean_name,axioms` such as formal-math-library/quantum-topology's
//      `pinnacles/axioms.csv` as well as 2-column `lean_name,axioms` exports).
//      Fails closed on `sorryAx`, `Lean.ofReduceBool` (native_decide),
//      `Lean.trustCompiler`, any unapproved custom axiom, empty theorem names,
//      malformed CSV quotes, or 0-row vacuous tables.
//   2. Verifies cryptographic SHA-256 identity of a locked `Statements.lean`
//      specification file against `--expected-sha256` (catching 1-byte silent AI
//      definition drift), plus optional comment/string-aware `--forbid-sorry`.
//   3. Verifies an optional in-toto DSSE v1.0 Ed25519 attestation envelope AND
//      cryptographically binds its signed payload to the exact audited CSV and
//      locked statement SHA-256 digests (blocking cross-file DSSE replay).
//
// License: Apache-2.0
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================
#pragma once

#include "aegiscert_raw_and_dsse.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <set>
#include <sstream>
#include <string>
#include <vector>

namespace Aegis::Cert::LeanAudit {

struct LeanAuditOptions {
    bool use_default_standard_axioms = true; // propext, Classical.choice, Quot.sound
    std::set<std::string> extra_allowed_axioms;
    std::string expected_statement_sha256;
    bool forbid_sorry_in_statement = false;
    bool require_dsse_binding = false;
    std::string dsse_pubkey_hex;
    std::string dsse_expected_payload_type;
};

struct LeanAxiomViolation {
    size_t row_number = 0; // 1-based data row number
    std::string theorem_name;
    std::string axiom_name;
    std::string reason;
};

struct LeanAuditReport {
    bool ok = false;
    int verdict = -9710;
    std::string verdict_name = "REJECTED_AUDIT_FAILURE";
    size_t rows_checked = 0;
    size_t violations_count = 0;
    std::set<std::string> observed_axioms;
    std::vector<LeanAxiomViolation> violations;
    std::string axioms_csv_sha256;
    bool statement_checked = false;
    std::string statement_sha256;
    bool statement_sha_match = false;
    bool sorry_check_ran = false;
    size_t sorry_found_line = 0;
    bool dsse_checked = false;
    bool dsse_signature_valid = false;
    bool dsse_artifact_bound = false;
    std::string dsse_matched_keyid;
    std::string dsse_payload_type;
    std::string detail;
};

inline std::string to_lower_ascii(const std::string& s) {
    std::string out = s;
    for (char& c : out) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    return out;
}

inline std::string trim_ws(const std::string& s) {
    size_t b = 0;
    while (b < s.size() && (s[b] == ' ' || s[b] == '\t' || s[b] == '\r' || s[b] == '\n')) ++b;
    size_t e = s.size();
    while (e > b && (s[e - 1] == ' ' || s[e - 1] == '\t' || s[e - 1] == '\r' || s[e - 1] == '\n')) --e;
    return s.substr(b, e - b);
}

inline bool is_hex64(const std::string& s) {
    if (s.size() != 64u) return false;
    for (unsigned char c : s) {
        if (!std::isxdigit(c)) return false;
    }
    return true;
}

// Strict RFC 4180 CSV parser (handles CRLF, quoted fields, escaped "", UTF-8 BOM).
inline bool parse_rfc4180_csv(
    const std::string& raw,
    std::vector<std::vector<std::string>>& out_rows,
    std::string& err
) {
    out_rows.clear();
    size_t i = 0;
    // Strip optional UTF-8 BOM
    if (raw.size() >= 3u &&
        static_cast<unsigned char>(raw[0]) == 0xEFu &&
        static_cast<unsigned char>(raw[1]) == 0xBBu &&
        static_cast<unsigned char>(raw[2]) == 0xBFu) {
        i = 3u;
    }

    while (i < raw.size()) {
        // Skip completely blank lines
        if (raw[i] == '\r' || raw[i] == '\n') {
            ++i;
            continue;
        }
        std::vector<std::string> row;
        while (true) {
            std::string field;
            if (i < raw.size() && raw[i] == '"') {
                ++i; // opening quote
                bool closed = false;
                while (i < raw.size()) {
                    if (raw[i] == '"') {
                        if (i + 1u < raw.size() && raw[i + 1u] == '"') {
                            field.push_back('"');
                            i += 2u;
                        } else {
                            ++i;
                            closed = true;
                            break;
                        }
                    } else {
                        field.push_back(raw[i++]);
                    }
                }
                if (!closed) {
                    err = "Unterminated quoted field in axioms CSV";
                    return false;
                }
                // After closing quote, only optional horizontal spaces before delimiter/EOL
                while (i < raw.size() && (raw[i] == ' ' || raw[i] == '\t')) ++i;
                if (i < raw.size() && raw[i] != ',' && raw[i] != '\r' && raw[i] != '\n') {
                    err = "Unexpected character after closing quote in axioms CSV";
                    return false;
                }
            } else {
                while (i < raw.size() && raw[i] != ',' && raw[i] != '\r' && raw[i] != '\n') {
                    if (raw[i] == '"') {
                        err = "Unescaped quote inside unquoted CSV field";
                        return false;
                    }
                    field.push_back(raw[i++]);
                }
            }
            row.push_back(std::move(field));
            if (i < raw.size() && raw[i] == ',') {
                ++i;
                continue;
            }
            if (i < raw.size() && raw[i] == '\r') ++i;
            if (i < raw.size() && raw[i] == '\n') ++i;
            break;
        }
        out_rows.push_back(std::move(row));
    }
    return true;
}

// Scan Lean 4 source for standalone `sorry` or `admit` tokens while ignoring
// `--` line comments, nested `/- ... -/` block comments, and string literals.
// Returns 1-based line number of first forbidden token, or 0 if clean.
inline size_t find_lean_sorry_or_admit_line(const std::string& lean_src) {
    size_t line = 1;
    size_t i = 0;
    const size_t n = lean_src.size();
    int block_comment_depth = 0;
    bool in_line_comment = false;
    bool in_string = false;
    bool escaped = false;

    auto is_ident_char = [](unsigned char c) {
        return std::isalnum(c) != 0 || c == '_' || c == '\'' || c == '.';
    };

    while (i < n) {
        const char ch = lean_src[i];
        const char next = (i + 1u < n) ? lean_src[i + 1u] : '\0';

        if (ch == '\n') {
            in_line_comment = false;
            escaped = false;
            ++line;
            ++i;
            continue;
        }
        if (in_line_comment) {
            ++i;
            continue;
        }
        if (block_comment_depth > 0) {
            if (ch == '/' && next == '-') {
                ++block_comment_depth;
                i += 2u;
            } else if (ch == '-' && next == '/') {
                --block_comment_depth;
                i += 2u;
            } else {
                ++i;
            }
            continue;
        }
        if (in_string) {
            if (escaped) {
                escaped = false;
            } else if (ch == '\\') {
                escaped = true;
            } else if (ch == '"') {
                in_string = false;
            }
            ++i;
            continue;
        }

        if (ch == '-' && next == '-') {
            in_line_comment = true;
            i += 2u;
            continue;
        }
        if (ch == '/' && next == '-') {
            block_comment_depth = 1;
            i += 2u;
            continue;
        }
        if (ch == '"') {
            in_string = true;
            ++i;
            continue;
        }

        if (std::isalpha(static_cast<unsigned char>(ch)) || ch == '_') {
            const size_t start = i;
            while (i < n && is_ident_char(static_cast<unsigned char>(lean_src[i]))) ++i;
            const std::string tok = lean_src.substr(start, i - start);
            if (tok == "sorry" || tok == "admit") {
                return line;
            }
            continue;
        }
        ++i;
    }
    return 0;
}

inline LeanAuditReport verify_lean_audit(
    const std::string& axioms_csv_bytes,
    const std::string* statement_bytes,
    const std::string* dsse_envelope_json,
    const LeanAuditOptions& opts
) {
    LeanAuditReport rep{};
    rep.axioms_csv_sha256 = sha256_hex(axioms_csv_bytes);

    std::set<std::string> allowed;
    if (opts.use_default_standard_axioms) {
        allowed.insert("propext");
        allowed.insert("Classical.choice");
        allowed.insert("Quot.sound");
    }
    for (const auto& a : opts.extra_allowed_axioms) {
        const std::string t = trim_ws(a);
        if (!t.empty()) allowed.insert(t);
    }

    // 1. Parse and audit axioms CSV
    std::vector<std::vector<std::string>> rows;
    std::string csv_err;
    if (!parse_rfc4180_csv(axioms_csv_bytes, rows, csv_err)) {
        rep.detail = "Axioms CSV parse error: " + csv_err;
        return rep;
    }
    if (rows.size() < 2u) {
        rep.detail = "Axioms CSV must contain a header row and at least 1 theorem row (fail-closed against empty audit)";
        return rep;
    }

    // Resolve header column indices (supports `no,lean_name,axioms` and `lean_name,axioms` / `theorem,axioms`)
    int name_col = -1;
    int axioms_col = -1;
    const auto& hdr = rows[0];
    for (size_t c = 0; c < hdr.size(); ++c) {
        const std::string h = to_lower_ascii(trim_ws(hdr[c]));
        if (h == "lean_name" || h == "theorem" || h == "name" || h == "declaration") {
            name_col = static_cast<int>(c);
        } else if (h == "axioms" || h == "axiom" || h == "used_axioms") {
            axioms_col = static_cast<int>(c);
        }
    }
    if (name_col < 0 || axioms_col < 0 || name_col == axioms_col) {
        rep.detail = "Unrecognized axioms CSV header (expected columns including 'lean_name'/'theorem' and 'axioms')";
        return rep;
    }

    const size_t expected_cols = hdr.size();
    for (size_t r = 1u; r < rows.size(); ++r) {
        const auto& row = rows[r];
        if (row.size() != expected_cols) {
            rep.detail = "Malformed CSV row " + std::to_string(r) + ": expected " +
                         std::to_string(expected_cols) + " columns, got " + std::to_string(row.size());
            return rep;
        }
        const std::string thm = trim_ws(row[static_cast<size_t>(name_col)]);
        const std::string ax_cell = trim_ws(row[static_cast<size_t>(axioms_col)]);
        if (thm.empty()) {
            rep.detail = "Empty theorem name at CSV row " + std::to_string(r);
            return rep;
        }
        ++rep.rows_checked;

        const std::string ax_lower = to_lower_ascii(ax_cell);
        if (ax_cell.empty() || ax_lower == "none" || ax_lower == "<none>" || ax_lower == "[]") {
            continue;
        }

        // Split comma or semicolon delimited axiom names
        size_t pos = 0;
        while (pos < ax_cell.size()) {
            size_t sep = ax_cell.find_first_of(",;", pos);
            if (sep == std::string::npos) sep = ax_cell.size();
            const std::string ax = trim_ws(ax_cell.substr(pos, sep - pos));
            pos = sep + 1u;
            if (ax.empty()) continue;
            rep.observed_axioms.insert(ax);
            if (allowed.count(ax) == 0u) {
                ++rep.violations_count;
                if (rep.violations.size() < 32u) {
                    std::string reason = "Unapproved custom or non-standard axiom";
                    if (ax == "sorryAx") reason = "Unproved sorryAx hole detected";
                    else if (ax == "Lean.ofReduceBool" || ax == "Lean.trustCompiler") {
                        reason = "Untrusted compiler/native_decide axiom detected";
                    }
                    rep.violations.push_back(LeanAxiomViolation{r, thm, ax, std::move(reason)});
                }
            }
        }
    }

    if (rep.rows_checked == 0u) {
        rep.detail = "Axioms CSV checked 0 theorem rows (fail-closed)";
        return rep;
    }

    // 2. Optional locked Statements.lean SHA-256 & --forbid-sorry verification
    if (statement_bytes != nullptr) {
        rep.statement_checked = true;
        rep.statement_sha256 = sha256_hex(*statement_bytes);
        if (!opts.expected_statement_sha256.empty()) {
            const std::string exp = to_lower_ascii(trim_ws(opts.expected_statement_sha256));
            rep.statement_sha_match = is_hex64(exp) && (rep.statement_sha256 == exp);
        } else {
            rep.statement_sha_match = true;
        }
        if (opts.forbid_sorry_in_statement) {
            rep.sorry_check_ran = true;
            rep.sorry_found_line = find_lean_sorry_or_admit_line(*statement_bytes);
        }
    } else if (!opts.expected_statement_sha256.empty()) {
        rep.detail = "--expected-sha256 requires --statement-file";
        return rep;
    }

    // 3. Optional DSSE v1.0 Ed25519 signature + cryptographic artifact binding
    if (dsse_envelope_json != nullptr || opts.require_dsse_binding) {
        rep.dsse_checked = true;
        if (dsse_envelope_json == nullptr || opts.dsse_pubkey_hex.empty()) {
            rep.detail = "DSSE verification requires both --dsse <envelope> and --pubkey <hex64|file>";
            return rep;
        }
        const auto drep = RawAndDsse::verify_dsse_ed25519(
            *dsse_envelope_json, opts.dsse_pubkey_hex, opts.dsse_expected_payload_type);
        rep.dsse_signature_valid = drep.ok;
        rep.dsse_matched_keyid = drep.matched_keyid;
        rep.dsse_payload_type = drep.payload_type;
        if (!drep.ok) {
            rep.detail = "DSSE verification failed: " + drep.detail;
            return rep;
        }

        // Decode signed payload to confirm it cryptographically binds to the exact audited artifact(s)
        RawAndDsse::DsseEnvelope env{};
        std::string perr;
        std::string decoded_payload;
        if (RawAndDsse::parse_dsse_envelope_json(*dsse_envelope_json, env, perr) &&
            RawAndDsse::base64_decode_strict(env.payload_b64, decoded_payload)) {
            const std::string lower_payload = to_lower_ascii(decoded_payload);
            const bool binds_csv =
                (drep.payload_sha256 == rep.axioms_csv_sha256) ||
                (lower_payload.find(rep.axioms_csv_sha256) != std::string::npos);
            const bool binds_stmt =
                (!rep.statement_checked) ||
                (lower_payload.find(rep.statement_sha256) != std::string::npos);
            rep.dsse_artifact_bound = binds_csv && binds_stmt;
        }
        if (!rep.dsse_artifact_bound) {
            rep.detail = "DSSE signature is valid, but signed payload does NOT bind to the audited axioms CSV / locked statement SHA-256 (cross-file replay rejected)";
            return rep;
        }
    }

    // 4. Final fail-closed verdict gate
    if (rep.violations_count > 0u) {
        rep.verdict = -9710;
        rep.verdict_name = "REJECTED_FORBIDDEN_AXIOM";
        rep.detail = "Found " + std::to_string(rep.violations_count) + " forbidden axiom usage(s); first: " +
                     rep.violations[0].theorem_name + " uses '" + rep.violations[0].axiom_name + "'";
        return rep;
    }
    if (rep.statement_checked && !rep.statement_sha_match) {
        rep.verdict = -9731;
        rep.verdict_name = "REJECTED_LOCKED_STATEMENT_DRIFT";
        rep.detail = "Locked statement SHA-256 mismatch (expected " +
                     to_lower_ascii(trim_ws(opts.expected_statement_sha256)) + ", got " + rep.statement_sha256 + ")";
        return rep;
    }
    if (rep.sorry_check_ran && rep.sorry_found_line > 0u) {
        rep.verdict = -9710;
        rep.verdict_name = "REJECTED_SORRY_IN_SPEC";
        rep.detail = "Forbidden 'sorry'/'admit' token detected in Lean file at line " +
                     std::to_string(rep.sorry_found_line);
        return rep;
    }

    rep.ok = true;
    rep.verdict = 1;
    rep.verdict_name = "VERIFIED_LEAN_AUDIT_PASS";
    rep.detail = "Verified " + std::to_string(rep.rows_checked) + " Lean theorem row(s) with 0 forbidden axioms" +
                 (rep.statement_checked ? "; locked statement SHA-256 verified" : "") +
                 (rep.dsse_checked ? "; DSSE v1.0 Ed25519 attestation bound" : "");
    return rep;
}

inline std::string serialize_lean_audit_json(const LeanAuditReport& r) {
    auto esc = [](const std::string& s) { return RawAndDsse::dsse_json_escape(s); };
    std::ostringstream o;
    o << "{"
      << "\"ok\":" << (r.ok ? "true" : "false")
      << ",\"mode\":\"LEAN4_AXIOM_AND_SPEC_AUDIT_V1\""
      << ",\"verdict\":" << r.verdict
      << ",\"verdictName\":\"" << esc(r.verdict_name) << "\""
      << ",\"rowsChecked\":" << r.rows_checked
      << ",\"violationsCount\":" << r.violations_count
      << ",\"axiomsCsvSha256\":\"" << r.axioms_csv_sha256 << "\""
      << ",\"observedAxioms\":[";
    bool first = true;
    for (const auto& ax : r.observed_axioms) {
        if (!first) o << ",";
        first = false;
        o << "\"" << esc(ax) << "\"";
    }
    o << "],\"violations\":[";
    for (size_t i = 0; i < r.violations.size(); ++i) {
        if (i > 0u) o << ",";
        o << "{\"row\":" << r.violations[i].row_number
          << ",\"theorem\":\"" << esc(r.violations[i].theorem_name) << "\""
          << ",\"axiom\":\"" << esc(r.violations[i].axiom_name) << "\""
          << ",\"reason\":\"" << esc(r.violations[i].reason) << "\"}";
    }
    o << "],\"statementChecked\":" << (r.statement_checked ? "true" : "false")
      << ",\"statementSha256\":\"" << r.statement_sha256 << "\""
      << ",\"statementShaMatch\":" << (r.statement_sha_match ? "true" : "false")
      << ",\"sorryCheckRan\":" << (r.sorry_check_ran ? "true" : "false")
      << ",\"sorryFoundLine\":" << r.sorry_found_line
      << ",\"dsseChecked\":" << (r.dsse_checked ? "true" : "false")
      << ",\"dsseSignatureValid\":" << (r.dsse_signature_valid ? "true" : "false")
      << ",\"dsseArtifactBound\":" << (r.dsse_artifact_bound ? "true" : "false")
      << ",\"dsseMatchedKeyid\":\"" << esc(r.dsse_matched_keyid) << "\""
      << ",\"networkRequired\":false"
      << ",\"detail\":\"" << esc(r.detail) << "\"}";
    return o.str();
}

} // namespace Aegis::Cert::LeanAudit
