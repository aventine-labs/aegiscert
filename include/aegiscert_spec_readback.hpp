// @doc_ref: DOC-117 | @work_order: AL-DEV-1040 (AL-CAP-0206)
// ==============================================================================
// AEGISCERT STANDALONE DEFINITION-FIDELITY MODULE (PURE MEMORY, ZERO I/O)
//   - `aegiscert spec-readback <file.aeg> [--json]`
//     Deterministic AST-to-plain-English contract readback + axiom/assumption
//     ledger (zero LLM, zero external solver).
//   - `aegiscert check-locked-spec --spec <locked.aeg.spec> --impl <impl.aeg>
//     [--expected-spec-sha256 <hex64>] [--json]`
//     Offline SHA-256 + exported signature + @secret taint + exact locked
//     @requires/@ensures fidelity check + syntactic vacuity/tautology rejection.
//   - Embedded inside `aegiscert passport --spec <locked.aeg.spec>` Assurance
//     Passports for human-auditable proof provenance.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================

#ifndef AEGISCERT_SPEC_READBACK_HPP_INCLUDED
#define AEGISCERT_SPEC_READBACK_HPP_INCLUDED

#include "aegiscert_kernel.hpp"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <map>
#include <sstream>
#include <string>
#include <vector>

namespace Aegis::Cert::SpecReadback {

inline constexpr int64_t kVerdictOk = 1;
inline constexpr int64_t kErrVacuousPrecondition = -9720;
inline constexpr int64_t kErrTautologicalPostcondition = -9721;
inline constexpr int64_t kErrLockedSpecMismatch = -9731;

struct ParamSpec {
    std::string name;
    std::string aegis_type;
    bool is_secret = false;
};

struct FnContract {
    std::string name;
    bool is_exported = false;
    bool is_test = false;
    std::vector<ParamSpec> params;
    ParamSpec return_spec{"result", "void", false};
    std::vector<std::string> qualifiers;
    std::vector<std::string> requires_clauses;
    std::vector<std::string> ensures_clauses;
    std::vector<std::string> verify_clauses;
};

struct FnReadback {
    std::string name;
    bool is_exported = false;
    bool is_test = false;
    std::string signature;
    std::vector<std::string> qualifiers;
    std::vector<std::string> secret_params;
    std::vector<std::string> raw_requires;
    std::vector<std::string> raw_ensures;
    std::vector<std::string> assumptions_plain_english;
    std::vector<std::string> guarantees_plain_english;
    std::vector<std::string> verifies_plain_english;
};

struct AxiomEntry {
    std::string id;
    std::string category;
    std::string summary;
};

struct SpecReadbackReport {
    bool ok = false;
    int64_t verdict = kErrLockedSpecMismatch;
    std::string file_sha256;
    std::string module_name;
    size_t exported_function_count = 0;
    size_t total_requires_clauses = 0;
    size_t total_ensures_clauses = 0;
    size_t total_verify_witnesses = 0;
    std::vector<FnReadback> functions;
    std::vector<AxiomEntry> axiom_ledger;
    std::string plain_english_summary;
};

struct LockedSpecFnStatus {
    std::string fn_name;
    bool signature_match = false;
    bool taint_match = false;
    bool requires_exact_match = false;
    bool ensures_exact_match = false;
    int64_t verdict = kVerdictOk;
    std::string detail;
};

struct LockedSpecCheckReport {
    bool ok = false;
    int64_t verdict = kErrLockedSpecMismatch;
    std::string spec_sha256;
    std::string impl_sha256;
    bool spec_hash_pin_checked = false;
    bool spec_hash_pin_matched = true;
    size_t exported_functions_checked = 0;
    std::string detail;
    std::vector<LockedSpecFnStatus> functions;
};

inline std::string sr_trim(const std::string& s) {
    size_t a = 0;
    while (a < s.size() && std::isspace(static_cast<unsigned char>(s[a])) != 0) ++a;
    size_t b = s.size();
    while (b > a && std::isspace(static_cast<unsigned char>(s[b - 1u])) != 0) --b;
    return s.substr(a, b - a);
}

inline std::string sr_to_lower(std::string s) {
    for (char& c : s) {
        c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
    }
    return s;
}

inline bool sr_is_hex64(const std::string& s) {
    if (s.size() != 64u) return false;
    for (char c : s) {
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'))) {
            return false;
        }
    }
    return true;
}

inline std::string sr_json_escape(const std::string& s) {
    std::ostringstream oss;
    for (unsigned char c : s) {
        switch (c) {
            case '"': oss << "\\\""; break;
            case '\\': oss << "\\\\"; break;
            case '\n': oss << "\\n"; break;
            case '\r': oss << "\\r"; break;
            case '\t': oss << "\\t"; break;
            default:
                if (c < 0x20) {
                    oss << " ";
                } else {
                    oss << static_cast<char>(c);
                }
        }
    }
    return oss.str();
}

inline std::string normalize_clause_ws(const std::string& raw) {
    std::string out;
    out.reserve(raw.size());
    bool in_ws = false;
    for (unsigned char uc : raw) {
        if (std::isspace(uc) != 0) {
            if (!out.empty()) in_ws = true;
        } else {
            if (in_ws) {
                out.push_back(' ');
                in_ws = false;
            }
            out.push_back(static_cast<char>(uc));
        }
    }
    return out;
}

inline std::vector<std::string> normalize_clause_set(const std::vector<std::string>& clauses) {
    std::vector<std::string> out;
    out.reserve(clauses.size());
    for (const auto& c : clauses) {
        const std::string n = normalize_clause_ws(c);
        if (!n.empty()) out.push_back(n);
    }
    std::sort(out.begin(), out.end());
    return out;
}

inline std::string strip_comments_preserve_lines(const std::string& src) {
    std::string out;
    out.reserve(src.size());
    size_t i = 0;
    const size_t n = src.size();
    while (i < n) {
        if (src[i] == '"') {
            out.push_back(src[i++]);
            while (i < n) {
                if (src[i] == '\\' && i + 1u < n) {
                    out.push_back(src[i++]);
                    out.push_back(src[i++]);
                    continue;
                }
                out.push_back(src[i]);
                if (src[i++] == '"') break;
            }
            continue;
        }
        if (i + 1u < n && src[i] == '/' && src[i + 1u] == '/') {
            while (i < n && src[i] != '\n') ++i;
            continue;
        }
        if (i + 1u < n && src[i] == '/' && src[i + 1u] == '*') {
            i += 2u;
            while (i + 1u < n && !(src[i] == '*' && src[i + 1u] == '/')) {
                if (src[i] == '\n') out.push_back('\n');
                ++i;
            }
            if (i + 1u < n) i += 2u;
            continue;
        }
        out.push_back(src[i++]);
    }
    return out;
}

inline ParamSpec parse_param_spec(const std::string& raw_name, const std::string& raw_type) {
    std::string n = sr_trim(raw_name);
    std::string t = sr_trim(raw_type);
    bool sec = false;
    while (true) {
        if (n.rfind("mut ", 0) == 0) { n = sr_trim(n.substr(4)); continue; }
        if (n.rfind("@secret ", 0) == 0) { sec = true; n = sr_trim(n.substr(8)); continue; }
        break;
    }
    while (true) {
        if (t.rfind("mut ", 0) == 0) { t = sr_trim(t.substr(4)); continue; }
        if (t.rfind("@secret ", 0) == 0) { sec = true; t = sr_trim(t.substr(8)); continue; }
        break;
    }
    return ParamSpec{n, t, sec};
}

inline std::vector<FnContract> parse_aeg_contracts(const std::string& raw_src) {
    const std::string s = strip_comments_preserve_lines(raw_src);
    std::vector<FnContract> fns;
    std::vector<std::string> pending_req;
    std::vector<std::string> pending_ens;
    std::vector<std::string> pending_ver;
    std::vector<std::string> pending_qual;
    bool pending_is_test = false;

    size_t i = 0;
    const size_t n = s.size();
    while (i < n) {
        while (i < n && std::isspace(static_cast<unsigned char>(s[i])) != 0) ++i;
        if (i >= n) break;

        if (s[i] == '@') {
            ++i;
            const size_t id0 = i;
            while (i < n && (std::isalnum(static_cast<unsigned char>(s[i])) != 0 || s[i] == '_')) ++i;
            const std::string dec = s.substr(id0, i - id0);
            while (i < n && (s[i] == ' ' || s[i] == '\t')) ++i;
            std::string arg;
            if (i < n && s[i] == '(') {
                int depth = 1;
                ++i;
                const size_t a0 = i;
                while (i < n && depth > 0) {
                    if (s[i] == '(') ++depth;
                    else if (s[i] == ')') --depth;
                    if (depth > 0) ++i;
                }
                arg = sr_trim(s.substr(a0, i - a0));
                if (i < n && s[i] == ')') ++i;
            }
            if (dec == "requires" && !arg.empty()) pending_req.push_back(arg);
            else if (dec == "ensures" && !arg.empty()) pending_ens.push_back(arg);
            else if (dec == "verify" && !arg.empty()) pending_ver.push_back(arg);
            else if (dec == "test") pending_is_test = true;
            else if (dec == "pure" || dec == "no_heap" || dec == "deterministic" ||
                     dec == "constant_time" || dec == "no_panic") {
                pending_qual.push_back("@" + dec);
            } else if (dec == "max_iters" || dec == "max_cost") {
                pending_qual.push_back("@" + dec + "(" + arg + ")");
            }
            continue;
        }

        auto match_kw = [&](const char* kw) -> bool {
            const size_t kl = std::strlen(kw);
            if (i + kl > n || s.compare(i, kl, kw) != 0) return false;
            if (i > 0 && (std::isalnum(static_cast<unsigned char>(s[i - 1u])) != 0 || s[i - 1u] == '_')) return false;
            if (i + kl < n && (std::isalnum(static_cast<unsigned char>(s[i + kl])) != 0 || s[i + kl] == '_')) return false;
            return true;
        };

        bool exported = false;
        const size_t save_i = i;
        if (match_kw("export") || match_kw("pub") || match_kw("public")) {
            exported = true;
            while (i < n && std::isspace(static_cast<unsigned char>(s[i])) == 0) ++i;
            while (i < n && std::isspace(static_cast<unsigned char>(s[i])) != 0) ++i;
        }
        if (match_kw("fn")) {
            i += 2u;
            while (i < n && std::isspace(static_cast<unsigned char>(s[i])) != 0) ++i;
            const size_t fn0 = i;
            while (i < n && (std::isalnum(static_cast<unsigned char>(s[i])) != 0 || s[i] == '_')) ++i;
            const std::string fn_name = s.substr(fn0, i - fn0);
            while (i < n && std::isspace(static_cast<unsigned char>(s[i])) != 0) ++i;
            if (!fn_name.empty() && i < n && s[i] == '(') {
                int pdepth = 1;
                ++i;
                const size_t p0 = i;
                while (i < n && pdepth > 0) {
                    if (s[i] == '(') ++pdepth;
                    else if (s[i] == ')') --pdepth;
                    if (pdepth > 0) ++i;
                }
                const std::string params_raw = s.substr(p0, i - p0);
                if (i < n && s[i] == ')') ++i;
                while (i < n && std::isspace(static_cast<unsigned char>(s[i])) != 0) ++i;
                std::string ret_raw = "void";
                if (i + 1u < n && s[i] == '-' && s[i + 1u] == '>') {
                    i += 2u;
                    const size_t r0 = i;
                    while (i < n && s[i] != '{' && s[i] != ';') ++i;
                    ret_raw = sr_trim(s.substr(r0, i - r0));
                }
                if (i < n && s[i] == '{') {
                    int bdepth = 1;
                    ++i;
                    while (i < n && bdepth > 0) {
                        if (s[i] == '{') ++bdepth;
                        else if (s[i] == '}') --bdepth;
                        ++i;
                    }
                } else if (i < n && s[i] == ';') {
                    ++i;
                }

                FnContract fc{};
                fc.name = fn_name;
                fc.is_exported = exported;
                fc.is_test = pending_is_test;
                fc.qualifiers = std::move(pending_qual);
                fc.requires_clauses = std::move(pending_req);
                fc.ensures_clauses = std::move(pending_ens);
                fc.verify_clauses = std::move(pending_ver);
                pending_qual.clear();
                pending_req.clear();
                pending_ens.clear();
                pending_ver.clear();
                pending_is_test = false;
                fc.return_spec = parse_param_spec("result", ret_raw);

                size_t cur = 0;
                int adepth = 0;
                for (size_t k = 0; k <= params_raw.size(); ++k) {
                    if (k < params_raw.size()) {
                        if (params_raw[k] == '<' || params_raw[k] == '[' || params_raw[k] == '(') ++adepth;
                        else if (params_raw[k] == '>' || params_raw[k] == ']' || params_raw[k] == ')') --adepth;
                    }
                    if (k == params_raw.size() || (params_raw[k] == ',' && adepth == 0)) {
                        const std::string item = sr_trim(params_raw.substr(cur, k - cur));
                        cur = k + 1u;
                        const size_t colon = item.find(':');
                        if (colon != std::string::npos) {
                            fc.params.push_back(parse_param_spec(
                                item.substr(0, colon),
                                item.substr(colon + 1u)
                            ));
                        }
                    }
                }
                fns.push_back(std::move(fc));
                continue;
            }
        }
        i = save_i;
        pending_qual.clear();
        pending_req.clear();
        pending_ens.clear();
        pending_ver.clear();
        pending_is_test = false;
        while (i < n && s[i] != '\n' && s[i] != ';' && s[i] != '}') ++i;
        if (i < n) ++i;
    }
    return fns;
}

inline std::string extract_module_name(const std::string& raw_src) {
    const std::string s = strip_comments_preserve_lines(raw_src);
    std::istringstream iss(s);
    std::string line;
    while (std::getline(iss, line)) {
        const std::string t = sr_trim(line);
        if (t.rfind("module ", 0) == 0) {
            std::string rest = sr_trim(t.substr(7));
            if (!rest.empty() && rest.back() == ';') rest.pop_back();
            return sr_trim(rest);
        }
    }
    return "";
}

inline std::string clause_to_plain_english(const std::string& raw) {
    const std::string norm = normalize_clause_ws(raw);
    std::string out;
    out.reserve(norm.size() * 2u);
    size_t i = 0;
    const size_t n = norm.size();
    while (i < n) {
        if (i + 2u < n && norm.compare(i, 3u, "==>") == 0) { out.append(" implies "); i += 3u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, "&&") == 0) { out.append(" AND "); i += 2u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, "||") == 0) { out.append(" OR "); i += 2u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, ">=") == 0) { out.append(" is at least "); i += 2u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, "<=") == 0) { out.append(" is at most "); i += 2u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, "!=") == 0) { out.append(" does not equal "); i += 2u; continue; }
        if (i + 1u < n && norm.compare(i, 2u, "==") == 0) { out.append(" equals "); i += 2u; continue; }
        if (norm[i] == '>') { out.append(" is greater than "); ++i; continue; }
        if (norm[i] == '<') { out.append(" is less than "); ++i; continue; }
        if (norm[i] == '!' && (i + 1u >= n || norm[i + 1u] != '=')) { out.append("not "); ++i; continue; }
        out.push_back(norm[i++]);
    }
    return normalize_clause_ws(out);
}

inline bool is_obvious_vacuous_clause(const std::string& raw) {
    std::string compact;
    for (char c : raw) {
        if (std::isspace(static_cast<unsigned char>(c)) == 0 && c != '(' && c != ')') {
            compact.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(c))));
        }
    }
    return compact == "false" || compact == "0==1" || compact == "1==0" || compact == "0!=0" || compact == "1!=1";
}

inline bool is_obvious_tautology_clause(const std::string& raw) {
    std::string compact;
    for (char c : raw) {
        if (std::isspace(static_cast<unsigned char>(c)) == 0 && c != '(' && c != ')') {
            compact.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(c))));
        }
    }
    return compact == "true" || compact == "result==result" || compact == "1==1" || compact == "0==0";
}

inline SpecReadbackReport generate_spec_readback_bytes(const std::string& src_bytes) {
    SpecReadbackReport rep{};
    if (src_bytes.empty()) {
        rep.ok = false;
        rep.verdict = kErrLockedSpecMismatch;
        rep.plain_english_summary = "Empty specification source.";
        return rep;
    }

    rep.file_sha256 = Aegis::Cert::sha256_hex(src_bytes);
    rep.module_name = extract_module_name(src_bytes);
    const auto fns = parse_aeg_contracts(src_bytes);

    bool any_export_missing_ensures = false;
    std::ostringstream summary;
    summary << "AegisCert Deterministic Spec Readback";
    if (!rep.module_name.empty()) summary << " [module " << rep.module_name << "]";
    summary << " (SHA-256: " << rep.file_sha256 << ")\n";

    for (const auto& f : fns) {
        FnReadback fr{};
        fr.name = f.name;
        fr.is_exported = f.is_exported;
        fr.is_test = f.is_test;
        if (f.is_exported && !f.is_test) ++rep.exported_function_count;

        std::ostringstream sig;
        if (f.is_exported) sig << "export ";
        sig << "fn " << f.name << "(";
        for (size_t k = 0; k < f.params.size(); ++k) {
            if (k > 0) sig << ", ";
            if (f.params[k].is_secret) {
                sig << "@secret ";
                fr.secret_params.push_back(f.params[k].name);
            }
            sig << f.params[k].name << ": " << f.params[k].aegis_type;
        }
        sig << ") -> ";
        if (f.return_spec.is_secret) sig << "@secret ";
        sig << f.return_spec.aegis_type;
        fr.signature = sig.str();

        fr.qualifiers = f.qualifiers;
        fr.raw_requires = f.requires_clauses;
        fr.raw_ensures = f.ensures_clauses;
        rep.total_requires_clauses += fr.raw_requires.size();
        rep.total_ensures_clauses += fr.raw_ensures.size();
        rep.total_verify_witnesses += f.verify_clauses.size();

        if (fr.raw_requires.empty()) {
            fr.assumptions_plain_english.push_back(
                "No input @requires preconditions (total over declared parameter types)."
            );
        } else {
            for (const auto& c : fr.raw_requires) {
                fr.assumptions_plain_english.push_back("Assumes: " + clause_to_plain_english(c) + ".");
            }
        }

        if (fr.raw_ensures.empty()) {
            if (f.is_exported && !f.is_test) any_export_missing_ensures = true;
            fr.guarantees_plain_english.push_back(
                f.is_test ? "Test harness function (@test)."
                          : "WARNING: No @ensures postcondition declared for this function."
            );
        } else {
            for (const auto& c : fr.raw_ensures) {
                fr.guarantees_plain_english.push_back("Guarantees: " + clause_to_plain_english(c) + ".");
            }
        }

        for (const auto& v : f.verify_clauses) {
            fr.verifies_plain_english.push_back("Sanity witness: " + clause_to_plain_english(v) + ".");
        }

        summary << "\n- " << fr.signature;
        if (!fr.qualifiers.empty()) {
            summary << " [";
            for (size_t q = 0; q < fr.qualifiers.size(); ++q) {
                if (q > 0) summary << ", ";
                summary << fr.qualifiers[q];
            }
            summary << "]";
        }
        summary << "\n";
        for (const auto& a : fr.assumptions_plain_english) summary << "    * " << a << "\n";
        for (const auto& g : fr.guarantees_plain_english) summary << "    * " << g << "\n";
        for (const auto& w : fr.verifies_plain_english) summary << "    * " << w << "\n";

        rep.functions.push_back(std::move(fr));
    }

    rep.axiom_ledger.push_back({
        "STANDALONE_CHECKER_TCB",
        "VERIFICATION_TCB",
        "AegisCert checks proof certificates and locked .aeg.spec contracts offline with zero solver or network dependencies; Rocq 9.1.1 kernel soundness covers core proof rules."
    });
    rep.axiom_ledger.push_back({
        "DEFINITION_FIDELITY_BOUNDARY",
        "HUMAN_INTENT",
        "Formal verification proves Implementation => Specification, not Specification == Human Intent; review this plain-English readback and pin the locked .aeg.spec SHA-256."
    });
    rep.axiom_ledger.push_back({
        "TRANSLATION_AND_BINARY_BOUNDARY",
        "CODEGEN_AND_RUNTIME",
        "Source contract checks cover .aeg specifications; verify compiled backend equivalence via translation validation and compiled constant-time behavior via binary disassembly."
    });
    if (any_export_missing_ensures) {
        rep.axiom_ledger.push_back({
            "UNCONSTRAINED_POSTCONDITION_WARNING",
            "SPEC_COMPLETENESS",
            "At least one exported function has zero @ensures postconditions; add explicit postconditions before locking."
        });
    }

    summary << "\nAxiom and Assumption Ledger (" << rep.axiom_ledger.size() << " entries):\n";
    for (const auto& ax : rep.axiom_ledger) {
        summary << "  - [" << ax.category << "] " << ax.id << ": " << ax.summary << "\n";
    }

    rep.plain_english_summary = summary.str();
    rep.ok = true;
    rep.verdict = kVerdictOk;
    return rep;
}

inline LockedSpecCheckReport check_locked_spec_bytes(
    const std::string& spec_bytes,
    const std::string& impl_bytes,
    const std::string& expected_spec_sha256 = ""
) {
    LockedSpecCheckReport rep{};
    if (spec_bytes.empty() || impl_bytes.empty()) {
        rep.ok = false;
        rep.verdict = kErrLockedSpecMismatch;
        rep.detail = spec_bytes.empty() ? "Locked spec content is empty" : "Implementation source is empty";
        return rep;
    }

    rep.spec_sha256 = Aegis::Cert::sha256_hex(spec_bytes);
    rep.impl_sha256 = Aegis::Cert::sha256_hex(impl_bytes);

    if (!expected_spec_sha256.empty()) {
        rep.spec_hash_pin_checked = true;
        const std::string exp = sr_to_lower(expected_spec_sha256);
        if (!sr_is_hex64(exp) || exp != rep.spec_sha256) {
            rep.spec_hash_pin_matched = false;
            rep.ok = false;
            rep.verdict = kErrLockedSpecMismatch;
            rep.detail = "Locked spec SHA-256 mismatch against --expected-spec-sha256";
            return rep;
        }
        rep.spec_hash_pin_matched = true;
    }

    const auto spec_all = parse_aeg_contracts(spec_bytes);
    const auto impl_all = parse_aeg_contracts(impl_bytes);

    std::vector<FnContract> spec_exports;
    for (const auto& f : spec_all) {
        if (f.is_exported && !f.is_test) spec_exports.push_back(f);
    }
    if (spec_exports.empty()) {
        rep.ok = false;
        rep.verdict = kErrLockedSpecMismatch;
        rep.detail = "Locked spec declares zero exported functions";
        return rep;
    }

    std::map<std::string, FnContract> impl_exports;
    for (const auto& f : impl_all) {
        if (f.is_exported && !f.is_test) impl_exports[f.name] = f;
    }

    int64_t agg_verdict = kVerdictOk;
    std::string agg_detail;

    for (const auto& sf : spec_exports) {
        LockedSpecFnStatus st{};
        st.fn_name = sf.name;
        const auto it = impl_exports.find(sf.name);
        if (it == impl_exports.end()) {
            st.verdict = kErrLockedSpecMismatch;
            st.detail = "Exported function missing from implementation";
            if (agg_verdict == kVerdictOk) { agg_verdict = st.verdict; agg_detail = sf.name + ": " + st.detail; }
            rep.functions.push_back(std::move(st));
            continue;
        }
        const auto& imf = it->second;

        bool sig_ok = (sf.params.size() == imf.params.size() &&
                       sf.return_spec.aegis_type == imf.return_spec.aegis_type);
        bool taint_ok = (sf.return_spec.is_secret == imf.return_spec.is_secret);
        if (sig_ok) {
            for (size_t k = 0; k < sf.params.size(); ++k) {
                if (sf.params[k].name != imf.params[k].name ||
                    sf.params[k].aegis_type != imf.params[k].aegis_type) {
                    sig_ok = false;
                }
                if (sf.params[k].is_secret != imf.params[k].is_secret) {
                    taint_ok = false;
                }
            }
        }
        st.signature_match = sig_ok;
        st.taint_match = taint_ok;

        const auto s_req = normalize_clause_set(sf.requires_clauses);
        const auto i_req = normalize_clause_set(imf.requires_clauses);
        const auto s_ens = normalize_clause_set(sf.ensures_clauses);
        const auto i_ens = normalize_clause_set(imf.ensures_clauses);
        st.requires_exact_match = (s_req == i_req);
        st.ensures_exact_match = (s_ens == i_ens);

        bool vacuous = false;
        for (const auto& c : i_req) {
            if (is_obvious_vacuous_clause(c)) vacuous = true;
        }
        bool taut = false;
        for (const auto& c : i_ens) {
            if (is_obvious_tautology_clause(c)) taut = true;
        }

        if (!sig_ok || !taint_ok) {
            st.verdict = kErrLockedSpecMismatch;
            st.detail = !sig_ok ? "Function signature drifted from locked spec"
                                : "@secret taint qualifier drifted from locked spec";
        } else if (vacuous) {
            st.verdict = kErrVacuousPrecondition;
            st.detail = "Vacuous contradictory @requires clause detected";
        } else if (taut) {
            st.verdict = kErrTautologicalPostcondition;
            st.detail = "Tautological @ensures clause detected";
        } else if (!st.requires_exact_match || !st.ensures_exact_match) {
            st.verdict = kErrLockedSpecMismatch;
            st.detail = !st.requires_exact_match ? "@requires clauses drifted from locked spec"
                                                 : "@ensures clauses drifted from locked spec";
        } else {
            st.verdict = kVerdictOk;
            st.detail = "Locked spec signature, @secret qualifiers, and @requires/@ensures clauses matched";
        }

        if (st.verdict != kVerdictOk && agg_verdict == kVerdictOk) {
            agg_verdict = st.verdict;
            agg_detail = sf.name + ": " + st.detail;
        }
        rep.functions.push_back(std::move(st));
    }

    rep.exported_functions_checked = rep.functions.size();
    rep.ok = (agg_verdict == kVerdictOk);
    rep.verdict = agg_verdict;
    rep.detail = rep.ok ? "Locked .aeg.spec signature, @secret taint, and contract clauses verified offline" : agg_detail;
    return rep;
}

inline std::string serialize_spec_readback_json(const SpecReadbackReport& r) {
    auto emit_vec = [](std::ostringstream& oss, const std::vector<std::string>& v) {
        oss << "[";
        for (size_t i = 0; i < v.size(); ++i) {
            if (i > 0) oss << ",";
            oss << "\"" << sr_json_escape(v[i]) << "\"";
        }
        oss << "]";
    };
    std::ostringstream oss;
    oss << "{\"ok\":" << (r.ok ? "true" : "false")
        << ",\"mode\":\"LOCKED_SPEC_READBACK_V1\""
        << ",\"verdict\":" << r.verdict
        << ",\"fileSha256\":\"" << sr_json_escape(r.file_sha256) << "\""
        << ",\"moduleName\":\"" << sr_json_escape(r.module_name) << "\""
        << ",\"exportedFunctionCount\":" << r.exported_function_count
        << ",\"totalRequiresClauses\":" << r.total_requires_clauses
        << ",\"totalEnsuresClauses\":" << r.total_ensures_clauses
        << ",\"totalVerifyWitnesses\":" << r.total_verify_witnesses
        << ",\"functions\":[";
    for (size_t i = 0; i < r.functions.size(); ++i) {
        if (i > 0) oss << ",";
        const auto& f = r.functions[i];
        oss << "{\"name\":\"" << sr_json_escape(f.name) << "\""
            << ",\"isExported\":" << (f.is_exported ? "true" : "false")
            << ",\"isTest\":" << (f.is_test ? "true" : "false")
            << ",\"signature\":\"" << sr_json_escape(f.signature) << "\""
            << ",\"qualifiers\":";
        emit_vec(oss, f.qualifiers);
        oss << ",\"secretParams\":";
        emit_vec(oss, f.secret_params);
        oss << ",\"assumptionsPlainEnglish\":";
        emit_vec(oss, f.assumptions_plain_english);
        oss << ",\"guaranteesPlainEnglish\":";
        emit_vec(oss, f.guarantees_plain_english);
        oss << ",\"verifiesPlainEnglish\":";
        emit_vec(oss, f.verifies_plain_english);
        oss << "}";
    }
    oss << "],\"axiomAndAssumptionLedger\":[";
    for (size_t i = 0; i < r.axiom_ledger.size(); ++i) {
        if (i > 0) oss << ",";
        const auto& ax = r.axiom_ledger[i];
        oss << "{\"id\":\"" << sr_json_escape(ax.id) << "\""
            << ",\"category\":\"" << sr_json_escape(ax.category) << "\""
            << ",\"summary\":\"" << sr_json_escape(ax.summary) << "\"}";
    }
    oss << "],\"plainEnglishSummary\":\"" << sr_json_escape(r.plain_english_summary) << "\""
        << ",\"networkRequired\":false}";
    return oss.str();
}

inline std::string serialize_locked_spec_json(const LockedSpecCheckReport& r) {
    std::ostringstream oss;
    oss << "{\"ok\":" << (r.ok ? "true" : "false")
        << ",\"mode\":\"LOCKED_SPEC_READBACK_V1\""
        << ",\"verdict\":" << r.verdict
        << ",\"specSha256\":\"" << sr_json_escape(r.spec_sha256) << "\""
        << ",\"implSha256\":\"" << sr_json_escape(r.impl_sha256) << "\""
        << ",\"specHashPinChecked\":" << (r.spec_hash_pin_checked ? "true" : "false")
        << ",\"specHashPinMatched\":" << (r.spec_hash_pin_matched ? "true" : "false")
        << ",\"exportedFunctionsChecked\":" << r.exported_functions_checked
        << ",\"detail\":\"" << sr_json_escape(r.detail) << "\""
        << ",\"functions\":[";
    for (size_t i = 0; i < r.functions.size(); ++i) {
        if (i > 0) oss << ",";
        const auto& f = r.functions[i];
        oss << "{\"name\":\"" << sr_json_escape(f.fn_name) << "\""
            << ",\"signatureMatch\":" << (f.signature_match ? "true" : "false")
            << ",\"taintMatch\":" << (f.taint_match ? "true" : "false")
            << ",\"requiresExactMatch\":" << (f.requires_exact_match ? "true" : "false")
            << ",\"ensuresExactMatch\":" << (f.ensures_exact_match ? "true" : "false")
            << ",\"verdict\":" << f.verdict
            << ",\"detail\":\"" << sr_json_escape(f.detail) << "\"}";
    }
    oss << "],\"networkRequired\":false}";
    return oss.str();
}

} // namespace Aegis::Cert::SpecReadback

#endif // AEGISCERT_SPEC_READBACK_HPP_INCLUDED
