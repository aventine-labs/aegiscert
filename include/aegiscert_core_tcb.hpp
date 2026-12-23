// @doc_ref: DOC-117 | @work_order: AL-DEV-635 (AL-CAP-0074, AL-CAP-0075)
// ==============================================================================
// AEGISCERT CORE IN-MEMORY MATHEMATICAL TCB (include/aegiscert_core_tcb.hpp)
// Strictly < 1,000 LOC. Zero filesystem I/O. Zero subprocesses. Zero sockets.
// Contains ONLY pure deterministic in-memory proof & witness verifiers:
//   1. Propositional Tseitin Gate Biconditional & RUP/LRAT Verifier
//   2. Checked __int128 + Arbitrary-Precision BIGNUM Farkas + Chvatal-Gomory Verifier
// Machine-checked reference soundness: packages/aegis-cert/rocq/AegisCertSoundness.v
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGISCERT_CORE_TCB_HPP_INCLUDED
#define AEGISCERT_CORE_TCB_HPP_INCLUDED

#include <openssl/bn.h>
#include <openssl/sha.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace Aegis::Cert {
enum class EpistemicVerdict : int64_t {
    VERIFIED_UNSAT = 1,
    VERIFIED_SAT = 2,
    INVALID_CERTIFICATE = -9710,
    SOLVER_DISAGREEMENT = -9711,
    TRANSLATION_WITNESS_MISMATCH = -9715,
    CERT_COEFF_BOUND_EXCEEDED = -9716,
    UNSUPPORTED_CERTIFICATE = -9717,
    UNKNOWN = -9718,
    TIMEOUT = -9719,
    VACUOUS_PRECONDITION = -9720,
    TAUTOLOGICAL_POSTCONDITION = -9721,
    DEAD_BRANCH_VACUITY = -9722,
    WEAK_ASSERTION_MUTANT_SURVIVAL = -9723,
    ACERT_SIGNATURE_OR_DIGEST_INVALID = -9730,
    ACERT_PAYLOAD_CORRUPTED_OR_INCOMPLETE = -9731,
    ACERT_CHECKER_VERSION_REVOKED = -9732,
    ACERT_COMPOSITION_ASSUMPTION_MISMATCH = -9733,
    ACERT_APPLICABILITY_SUPERSEDED_OR_ENV_VIOLATED = -9734,
    RESOURCE_EXHAUSTION_UNRESOLVED = -9735
};

inline const char* verdict_name(int64_t v) noexcept {
    switch (v) {
        case 1: return "VERIFIED_UNSAT";
        case 2: return "VERIFIED_SAT";
        case -9710: return "INVALID_CERTIFICATE";
        case -9711: return "SOLVER_DISAGREEMENT";
        case -9715: return "TRANSLATION_WITNESS_MISMATCH";
        case -9716: return "CERT_COEFF_BOUND_EXCEEDED";
        case -9717: return "UNSUPPORTED_CERTIFICATE";
        case -9718: return "UNKNOWN";
        case -9719: return "TIMEOUT";
        case -9720: return "VACUOUS_PRECONDITION";
        case -9721: return "TAUTOLOGICAL_POSTCONDITION";
        case -9722: return "DEAD_BRANCH_VACUITY";
        case -9723: return "WEAK_ASSERTION_MUTANT_SURVIVAL";
        case -9730: return "ACERT_SIGNATURE_OR_DIGEST_INVALID";
        case -9731: return "ACERT_PAYLOAD_CORRUPTED_OR_INCOMPLETE";
        case -9732: return "ACERT_CHECKER_VERSION_REVOKED";
        case -9733: return "ACERT_COMPOSITION_ASSUMPTION_MISMATCH";
        case -9734: return "ACERT_APPLICABILITY_SUPERSEDED_OR_ENV_VIOLATED";
        case -9735: return "RESOURCE_EXHAUSTION_UNRESOLVED";
        default: return "UNCLASSIFIED_ERROR";
    }
}

// R37-06: Explicit separation of formal rule proof vs C++20 native implementation.
// Never collapse Gallina proof and independently authored C++20 code into one status.
struct ImplementationCorrespondenceRecord {
    const char* rule_soundness_status = "FORMALLY_ESTABLISHED_ROCQ_9_1_1_COQCHK";
    const char* reference_checker_status = "FORMALLY_VERIFIED_GALLINA_EXTRACTED_OCAML";
    const char* native_cpp20_status = "EMPIRICALLY_CROSS_VALIDATED_NATIVE_CHECKER";
    const char* native_cpp20_equivalence_proof = "NOT_ESTABLISHED_SEPARATE_IMPLEMENTATION";
    const char* native_machine_code_compilation = "UNVERIFIED_GCC_COMPILER_TCB";
};

enum class AssuranceClassification : uint8_t {
    INTERNAL_VERIFICATION = 1,
    EXTERNAL_SOLVER_CONSENSUS = 2,
    EXTERNAL_CERTIFICATE_VERIFICATION = 3,
    FORMALLY_VERIFIED_EXTERNAL_CHECKING = 4,
    CROSS_FOUNDATION_VERIFICATION = 5,
    INDEPENDENT_THIRD_PARTY_REPRODUCTION = 6,
    THIRD_PARTY_ORGANIZATIONAL_CERTIFICATION = 7
};

struct TcbBoundaryManifest {
    std::string tcb_parser_ast_domain = "aegis_ast_canonical_v1";
    std::string tcb_translation_mode = "verified_tseitin_or_direct_linear_matrix";
    std::string tcb_cert_checker = "aegiscert_standalone_rocq_backed_v1";
    std::vector<std::string> untrusted_search_engines;
};

inline std::string sha256_hex(const std::string& data) {
    unsigned char md[SHA256_DIGEST_LENGTH];
    SHA256(reinterpret_cast<const unsigned char*>(data.data()), data.size(), md);
    std::ostringstream hex;
    for (unsigned char b : md) hex << std::hex << std::setw(2) << std::setfill('0') << static_cast<int>(b);
    return hex.str();
}

// ==============================================================================
// 1. BOOLEAN AST + VERIFIED TSEITIN TRANSLATION + RUP/LRAT CHECKER
// ==============================================================================
enum class BoolGateOp : uint8_t { INPUT_VAR = 0, NOT_OP = 1, AND_OP = 2, OR_OP = 3, XOR_OP = 4, IMP_OP = 5, IFF_OP = 6 };
struct BoolAstNode { int32_t var_id = 1; BoolGateOp op = BoolGateOp::INPUT_VAR; int32_t left_var = 0; int32_t right_var = 0; };
struct CnfClause { int32_t id = 0; std::vector<int32_t> lits; };

struct LratStep {
    int32_t new_clause_id = 0;
    std::vector<int32_t> derived_lits;
    std::vector<int32_t> hint_ids;
    bool is_deletion = false;
    std::vector<int32_t> deleted_ids;
    LratStep() = default;
    LratStep(int32_t id, std::vector<int32_t> dl, std::vector<int32_t> hi)
        : new_clause_id(id), derived_lits(std::move(dl)), hint_ids(std::move(hi)) {}
};

class AegisCertLratAndTranslationVerifier {
public:
    static bool evaluate_bool_ast(
        const std::vector<BoolAstNode>& dag, int32_t root_lit,
        const std::unordered_map<int32_t, bool>& input_assignment, bool& out_root_true
    ) {
        if (dag.empty() || root_lit == 0) return false;
        std::unordered_map<int32_t, bool> val = input_assignment;
        for (const auto& n : dag) {
            if (n.var_id <= 0) return false;
            if (n.op == BoolGateOp::INPUT_VAR) {
                if (val.find(n.var_id) == val.end()) return false;
                continue;
            }
            const auto get_lit = [&](int32_t lit, bool& v_out) -> bool {
                if (lit == 0) return false;
                const auto it = val.find(std::abs(lit));
                if (it == val.end()) return false;
                v_out = (lit > 0) ? it->second : !it->second;
                return true;
            };
            bool lv = false, rv = false;
            if (!get_lit(n.left_var, lv)) return false;
            if (n.op != BoolGateOp::NOT_OP && !get_lit(n.right_var, rv)) return false;
            switch (n.op) {
                case BoolGateOp::NOT_OP: val[n.var_id] = !lv; break;
                case BoolGateOp::AND_OP: val[n.var_id] = (lv && rv); break;
                case BoolGateOp::OR_OP:  val[n.var_id] = (lv || rv); break;
                case BoolGateOp::XOR_OP: val[n.var_id] = (lv != rv); break;
                case BoolGateOp::IMP_OP: val[n.var_id] = (!lv || rv); break;
                case BoolGateOp::IFF_OP: val[n.var_id] = (lv == rv); break;
                default: return false;
            }
        }
        const auto rit = val.find(std::abs(root_lit));
        if (rit == val.end()) return false;
        out_root_true = (root_lit > 0) ? rit->second : !rit->second;
        return true;
    }

    static std::vector<CnfClause> canonical_tseitin_cnf(const std::vector<BoolAstNode>& dag, int32_t root_lit) {
        std::vector<CnfClause> out;
        int32_t next_id = 1;
        auto push = [&](std::initializer_list<int32_t> ls) {
            std::vector<int32_t> v(ls);
            std::sort(v.begin(), v.end());
            out.push_back(CnfClause{next_id++, std::move(v)});
        };
        for (const auto& n : dag) {
            const int32_t g = n.var_id, a = n.left_var, b = n.right_var;
            switch (n.op) {
                case BoolGateOp::INPUT_VAR: break;
                case BoolGateOp::NOT_OP: push({-g, -a}); push({g, a}); break;
                case BoolGateOp::AND_OP: push({-g, a}); push({-g, b}); push({g, -a, -b}); break;
                case BoolGateOp::OR_OP:  push({g, -a}); push({g, -b}); push({-g, a, b}); break;
                case BoolGateOp::XOR_OP: push({-g, -a, -b}); push({-g, a, b}); push({g, -a, b}); push({g, a, -b}); break;
                case BoolGateOp::IMP_OP: push({g, a}); push({g, -b}); push({-g, -a, b}); break;
                case BoolGateOp::IFF_OP: push({-g, -a, b}); push({-g, a, -b}); push({g, a, b}); push({g, -a, -b}); break;
            }
        }
        push({root_lit});
        return out;
    }

    static bool verify_tseitin_translation_soundness(
        const std::vector<BoolAstNode>& dag,
        int32_t root_lit,
        const std::vector<CnfClause>& submitted_cnf
    ) {
        if (dag.empty() || root_lit == 0) return false;
        const auto expected = canonical_tseitin_cnf(dag, root_lit);
        if (expected.size() != submitted_cnf.size()) return false;

        auto norm = [](std::vector<int32_t> v) {
            std::sort(v.begin(), v.end());
            v.erase(std::unique(v.begin(), v.end()), v.end());
            return v;
        };
        std::vector<std::vector<int32_t>> exp_set, sub_set;
        exp_set.reserve(expected.size());
        sub_set.reserve(submitted_cnf.size());
        for (const auto& c : expected) exp_set.push_back(norm(c.lits));
        for (const auto& c : submitted_cnf) {
            if (c.id <= 0 || c.lits.empty()) return false;
            sub_set.push_back(norm(c.lits));
        }
        std::sort(exp_set.begin(), exp_set.end());
        std::sort(sub_set.begin(), sub_set.end());
        return exp_set == sub_set;
    }

    static bool verify_lrat_certificate(
        const std::vector<CnfClause>& base_clauses,
        const std::vector<LratStep>& proof_steps,
        size_t max_clauses_budget = 2000000,
        size_t max_steps_budget = 4000000,
        size_t max_hints_per_step = 262144
    ) {
        if (base_clauses.empty() || proof_steps.empty()) return false;
        if (base_clauses.size() > max_clauses_budget || proof_steps.size() > max_steps_budget) {
            return false; // Resource budget exceeded: fail closed, never accept
        }
        std::unordered_map<int32_t, std::vector<int32_t>> db;
        db.reserve(base_clauses.size() + proof_steps.size());
        int32_t max_var = 0;

        for (const auto& c : base_clauses) {
            if (c.id <= 0 || db.find(c.id) != db.end()) return false;
            if (c.lits.size() > max_hints_per_step) return false;
            for (int32_t l : c.lits) {
                if (l == 0) return false;
                max_var = std::max(max_var, std::abs(l));
            }
            db[c.id] = c.lits;
        }
        for (const auto& s : proof_steps) {
            if (s.hint_ids.size() > max_hints_per_step || s.derived_lits.size() > max_hints_per_step) {
                return false;
            }
            for (int32_t l : s.derived_lits) {
                if (l == 0) return false;
                max_var = std::max(max_var, std::abs(l));
            }
        }
        if (max_var <= 0 || max_var > 2000000) return false;

        std::vector<int8_t> assign(static_cast<size_t>(max_var + 1), 0);
        std::vector<int32_t> trail;
        trail.reserve(256);

        auto reset_trail = [&]() {
            for (int32_t v : trail) assign[static_cast<size_t>(v)] = 0;
            trail.clear();
        };
        auto set_lit_true = [&](int32_t lit) -> bool {
            const int32_t v = std::abs(lit);
            const int8_t want = (lit > 0) ? 1 : -1;
            const int8_t cur = assign[static_cast<size_t>(v)];
            if (cur == -want) return false;
            if (cur == 0) {
                assign[static_cast<size_t>(v)] = want;
                trail.push_back(v);
            }
            return true;
        };
        auto eval_lit = [&](int32_t lit) -> int8_t {
            const int8_t cur = assign[static_cast<size_t>(std::abs(lit))];
            if (cur == 0) return 0;
            return (lit > 0) ? cur : static_cast<int8_t>(-cur);
        };

        bool derived_empty = false;
        for (const auto& step : proof_steps) {
            if (step.is_deletion) {
                for (int32_t did : step.deleted_ids) {
                    db.erase(did);
                }
                continue;
            }
            if (step.new_clause_id <= 0 || db.find(step.new_clause_id) != db.end()) {
                return false;
            }
            reset_trail();

            bool trivial_tautology = false;
            for (int32_t l : step.derived_lits) {
                if (!set_lit_true(-l)) {
                    trivial_tautology = true;
                    break;
                }
            }

            bool conflict_reached = trivial_tautology;
            if (!conflict_reached) {
                for (int32_t hid : step.hint_ids) {
                    const auto it = db.find(hid);
                    if (it == db.end()) {
                        reset_trail();
                        return false;
                    }
                    int32_t unassigned_lit = 0;
                    int unassigned_count = 0;
                    bool clause_sat = false;
                    for (int32_t cl_lit : it->second) {
                        const int8_t ev = eval_lit(cl_lit);
                        if (ev == 1) {
                            clause_sat = true;
                            break;
                        }
                        if (ev == 0) {
                            unassigned_lit = cl_lit;
                            ++unassigned_count;
                        }
                    }
                    if (clause_sat) continue;
                    if (unassigned_count == 0) {
                        conflict_reached = true;
                        break;
                    }
                    if (unassigned_count == 1) {
                        if (!set_lit_true(unassigned_lit)) {
                            conflict_reached = true;
                            break;
                        }
                    } else {
                        reset_trail();
                        return false;
                    }
                }
            }

            reset_trail();
            if (!conflict_reached) return false;
            db[step.new_clause_id] = step.derived_lits;
            if (step.derived_lits.empty()) derived_empty = true;
        }
        return derived_empty;
    }

    static bool verify_syntactic_top_level_assert_false(const std::string& smt_text) {
        std::vector<std::vector<std::string>> top_sexprs;
        std::vector<std::string> cur_tokens;
        int depth = 0;
        size_t i = 0;
        const size_t n = smt_text.size();

        while (i < n) {
            const char c = smt_text[i];
            if (c == ';') {
                while (i < n && smt_text[i] != '\n') ++i;
                continue;
            }
            if (c == '"') {
                ++i;
                while (i < n) {
                    if (smt_text[i] == '"') {
                        if (i + 1 < n && smt_text[i + 1] == '"') { i += 2; continue; }
                        ++i;
                        break;
                    }
                    ++i;
                }
                if (depth == 1) cur_tokens.push_back("\"STR\"");
                continue;
            }
            if (c == '|') {
                ++i;
                while (i < n && smt_text[i] != '|') ++i;
                if (i < n) ++i;
                if (depth == 1) cur_tokens.push_back("|SYM|");
                continue;
            }
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { ++i; continue; }
            if (c == '(') {
                ++depth;
                if (depth == 1) { cur_tokens.clear(); cur_tokens.push_back("("); }
                else if (depth == 2) { cur_tokens.push_back("(NESTED)"); }
                ++i;
                continue;
            }
            if (c == ')') {
                if (depth <= 0) return false;
                if (depth == 1) {
                    cur_tokens.push_back(")");
                    top_sexprs.push_back(std::move(cur_tokens));
                    cur_tokens.clear();
                }
                --depth;
                ++i;
                continue;
            }
            size_t start = i;
            while (i < n) {
                const char tc = smt_text[i];
                if (tc == ' ' || tc == '\t' || tc == '\r' || tc == '\n' ||
                    tc == '(' || tc == ')' || tc == ';' || tc == '"' || tc == '|') {
                    break;
                }
                ++i;
            }
            if (depth == 1) cur_tokens.push_back(smt_text.substr(start, i - start));
        }
        if (depth != 0) return false;

        bool active_assert_false = false;
        bool checked_while_false = false;
        for (const auto& sx : top_sexprs) {
            if (sx.size() == 4 && sx[0] == "(" && sx[1] == "assert" && sx[2] == "false" && sx[3] == ")") {
                active_assert_false = true;
            } else if (sx.size() >= 3 && sx[0] == "(" &&
                       (sx[1] == "reset" || sx[1] == "reset-assertions" || sx[1] == "pop")) {
                active_assert_false = false;
            } else if (sx.size() == 3 && sx[0] == "(" && sx[1] == "check-sat" && sx[2] == ")") {
                if (!active_assert_false) return false;
                checked_while_false = true;
            }
        }
        return checked_while_false;
    }

    static bool parse_dimacs_cnf(const std::string& dimacs_text, std::vector<CnfClause>& out_clauses) {
        out_clauses.clear();
        std::istringstream iss(dimacs_text);
        std::string line;
        int32_t next_id = 1;
        std::vector<int32_t> cur_lits;
        while (std::getline(iss, line)) {
            size_t p = 0;
            while (p < line.size() && (line[p] == ' ' || line[p] == '\t' || line[p] == '\r')) ++p;
            if (p >= line.size() || line[p] == 'c' || line[p] == 'p') continue;
            std::istringstream ls(line.substr(p));
            int32_t lit = 0;
            while (ls >> lit) {
                if (lit == 0) {
                    out_clauses.push_back(CnfClause{next_id++, std::move(cur_lits)});
                    cur_lits.clear();
                } else {
                    cur_lits.push_back(lit);
                }
            }
        }
        return !out_clauses.empty();
    }

    static bool parse_ascii_lrat(const std::string& lrat_text, std::vector<LratStep>& out_steps) {
        out_steps.clear();
        std::istringstream iss(lrat_text);
        std::string line;
        while (std::getline(iss, line)) {
            size_t p = 0;
            while (p < line.size() && (line[p] == ' ' || line[p] == '\t' || line[p] == '\r')) ++p;
            if (p >= line.size() || line[p] == 'c') continue;
            std::istringstream ls(line.substr(p));
            int32_t step_id = 0;
            if (!(ls >> step_id)) continue;
            std::string tok;
            if (!(ls >> tok)) return false;
            LratStep st{};
            st.new_clause_id = step_id;
            if (tok == "d") {
                st.is_deletion = true;
                int32_t did = 0;
                while ((ls >> did) && did != 0) {
                    if (did > 0) st.deleted_ids.push_back(did);
                }
                out_steps.push_back(std::move(st));
                continue;
            }
            int32_t first_lit = std::atoi(tok.c_str());
            if (first_lit != 0) {
                st.derived_lits.push_back(first_lit);
                int32_t lit = 0;
                while ((ls >> lit) && lit != 0) st.derived_lits.push_back(lit);
            }
            int32_t hid = 0;
            while ((ls >> hid) && hid != 0) {
                if (hid < 0) return false;
                st.hint_ids.push_back(hid);
            }
            out_steps.push_back(std::move(st));
        }
        return !out_steps.empty();
    }

    static std::string serialize_dimacs_cnf(const std::vector<CnfClause>& clauses) {
        int32_t max_var = 0;
        for (const auto& cl : clauses) {
            for (int32_t lit : cl.lits) {
                const int32_t v = (lit < 0) ? -lit : lit;
                if (v > max_var) max_var = v;
            }
        }
        std::ostringstream oss;
        oss << "p cnf " << max_var << " " << clauses.size() << "\n";
        for (const auto& cl : clauses) {
            for (int32_t lit : cl.lits) oss << lit << " ";
            oss << "0\n";
        }
        return oss.str();
    }

    static std::string serialize_ascii_lrat(const std::vector<LratStep>& steps) {
        std::ostringstream oss;
        for (const auto& st : steps) {
            if (st.is_deletion) {
                oss << st.new_clause_id << " d";
                for (int32_t did : st.deleted_ids) oss << " " << did;
                oss << " 0\n";
            } else {
                oss << st.new_clause_id;
                for (int32_t lit : st.derived_lits) oss << " " << lit;
                oss << " 0";
                for (int32_t hid : st.hint_ids) oss << " " << hid;
                oss << " 0\n";
            }
        }
        return oss.str();
    }
};

// ==============================================================================
// 2. OVERFLOW-SAFE (__int128 -> BIGNUM) FARKAS + CHVATAL-GOMORY VERIFIER
// ==============================================================================
struct LinearInequalityRow {
    std::vector<std::string> coeffs_dec;
    std::string rhs_dec;
};

struct FarkasCgStep {
    std::vector<std::pair<size_t, std::string>> row_weights;
    std::string cg_divisor_dec = "1";
};

class AegisCertFarkasCgVerifier {
public:
    static constexpr int MAX_SAFE_BIGNUM_BITS = 16384;

    static bool evaluate_linear_system_witness(
        const std::vector<LinearInequalityRow>& base_rows,
        const std::vector<std::string>& witness_x_dec
    ) {
        if (base_rows.empty()) return false;
        const size_t nvars = base_rows[0].coeffs_dec.size();
        if (witness_x_dec.size() != nvars) return false;

        BN_CTX* ctx = BN_CTX_new();
        if (!ctx) return false;
        bool all_satisfied = true;

        std::vector<BIGNUM*> x_bn(nvars, nullptr);
        for (size_t j = 0; j < nvars; ++j) {
            if (!parse_strict_int_bn(witness_x_dec[j], &x_bn[j])) {
                all_satisfied = false;
                break;
            }
        }

        if (all_satisfied) {
            BIGNUM* sum = BN_new();
            BIGNUM* prod = BN_new();
            BIGNUM* aij = nullptr;
            BIGNUM* bi = nullptr;
            for (const auto& row : base_rows) {
                if (row.coeffs_dec.size() != nvars) { all_satisfied = false; break; }
                BN_zero(sum);
                for (size_t j = 0; j < nvars; ++j) {
                    if (!parse_strict_int_bn(row.coeffs_dec[j], &aij)) { all_satisfied = false; break; }
                    BN_mul(prod, aij, x_bn[j], ctx);
                    BN_add(sum, sum, prod);
                    BN_free(aij);
                    aij = nullptr;
                }
                if (!all_satisfied) break;
                if (!parse_strict_int_bn(row.rhs_dec, &bi)) { all_satisfied = false; break; }
                if (BN_cmp(sum, bi) > 0) {
                    all_satisfied = false;
                    BN_free(bi);
                    bi = nullptr;
                    break;
                }
                BN_free(bi);
                bi = nullptr;
            }
            if (aij) BN_free(aij);
            if (bi) BN_free(bi);
            BN_free(sum);
            BN_free(prod);
        }

        for (BIGNUM* p : x_bn) if (p) BN_free(p);
        BN_CTX_free(ctx);
        return all_satisfied;
    }

    static int64_t verify_farkas_cg_certificate(
        const std::vector<LinearInequalityRow>& base_rows,
        const std::vector<FarkasCgStep>& steps,
        uint64_t& out_bignum_fallbacks
    ) {
        out_bignum_fallbacks = 0;
        if (base_rows.empty() || steps.empty()) return -9710;
        const size_t nvars = base_rows[0].coeffs_dec.size();
        for (const auto& r : base_rows) {
            if (r.coeffs_dec.size() != nvars) return -9710;
        }

        bool need_bignum = false;
        const int64_t fast_rc = try_fast_checked_i128(base_rows, steps, need_bignum);
        if (!need_bignum) return fast_rc;

        ++out_bignum_fallbacks;
        return verify_exact_bignum(base_rows, steps);
    }

private:
    static bool parse_i128_checked(const std::string& s, __int128& out) noexcept {
        if (s.empty()) return false;
        size_t i = 0;
        bool neg = false;
        if (s[0] == '-') { neg = true; i = 1; }
        else if (s[0] == '+') { i = 1; }
        if (i >= s.size()) return false;

        unsigned __int128 acc = 0;
        const unsigned __int128 max_pos = (static_cast<unsigned __int128>(1) << 126);
        for (; i < s.size(); ++i) {
            const char c = s[i];
            if (c < '0' || c > '9') return false;
            if (acc > max_pos / 10u) return false;
            acc = acc * 10u + static_cast<unsigned __int128>(c - '0');
        }
        out = neg ? -static_cast<__int128>(acc) : static_cast<__int128>(acc);
        return true;
    }

    static __int128 floor_div_i128(__int128 num, __int128 den) noexcept {
        const __int128 q = num / den;
        const __int128 r = num % den;
        if (r < 0) return q - 1;
        return q;
    }

    static int64_t try_fast_checked_i128(
        const std::vector<LinearInequalityRow>& base_rows,
        const std::vector<FarkasCgStep>& steps,
        bool& out_overflowed
    ) noexcept {
        out_overflowed = false;
        const size_t nvars = base_rows[0].coeffs_dec.size();
        struct Row128 {
            std::vector<__int128> a;
            __int128 b = 0;
        };
        std::vector<Row128> rows;
        rows.reserve(base_rows.size() + steps.size());

        for (const auto& r : base_rows) {
            Row128 r128;
            r128.a.resize(nvars, 0);
            for (size_t j = 0; j < nvars; ++j) {
                if (!parse_i128_checked(r.coeffs_dec[j], r128.a[j])) { out_overflowed = true; return 0; }
            }
            if (!parse_i128_checked(r.rhs_dec, r128.b)) { out_overflowed = true; return 0; }
            rows.push_back(std::move(r128));
        }

        bool contradiction = false;
        for (const auto& st : steps) {
            if (st.row_weights.empty()) return -9710;
            __int128 div_d = 1;
            if (!parse_i128_checked(st.cg_divisor_dec, div_d)) { out_overflowed = true; return 0; }
            if (div_d <= 0) return -9710;

            Row128 derived;
            derived.a.assign(nvars, 0);
            derived.b = 0;
            bool any_positive = false;

            for (const auto& [idx, w_str] : st.row_weights) {
                if (idx >= rows.size()) return -9710;
                __int128 w = 0;
                if (!parse_i128_checked(w_str, w)) { out_overflowed = true; return 0; }
                if (w < 0) return -9710;
                if (w > 0) any_positive = true;

                for (size_t j = 0; j < nvars; ++j) {
                    __int128 prod = 0;
                    if (__builtin_mul_overflow(w, rows[idx].a[j], &prod) ||
                        __builtin_add_overflow(derived.a[j], prod, &derived.a[j])) {
                        out_overflowed = true;
                        return 0;
                    }
                }
                __int128 b_prod = 0;
                if (__builtin_mul_overflow(w, rows[idx].b, &b_prod) ||
                    __builtin_add_overflow(derived.b, b_prod, &derived.b)) {
                    out_overflowed = true;
                    return 0;
                }
            }
            if (!any_positive) return -9710;

            if (div_d > 1) {
                for (size_t j = 0; j < nvars; ++j) {
                    if (derived.a[j] % div_d != 0) return -9710;
                    derived.a[j] /= div_d;
                }
                derived.b = floor_div_i128(derived.b, div_d);
            }

            bool all_zero = true;
            for (size_t j = 0; j < nvars; ++j) {
                if (derived.a[j] != 0) { all_zero = false; break; }
            }
            if (all_zero && derived.b < 0) contradiction = true;
            rows.push_back(std::move(derived));
        }
        return contradiction ? 1 : -9710;
    }

    static bool parse_strict_int_bn(const std::string& s, BIGNUM** out_bn) {
        *out_bn = nullptr;
        if (s.empty()) return false;
        size_t i = (s[0] == '-') ? 1 : 0;
        if (i >= s.size()) return false;
        for (; i < s.size(); ++i) {
            if (s[i] < '0' || s[i] > '9') return false;
        }
        if (BN_dec2bn(out_bn, s.c_str()) == 0 || *out_bn == nullptr) return false;
        if (BN_num_bits(*out_bn) > MAX_SAFE_BIGNUM_BITS) {
            BN_free(*out_bn);
            *out_bn = nullptr;
            return false;
        }
        return true;
    }

    static int64_t verify_exact_bignum(
        const std::vector<LinearInequalityRow>& base_rows,
        const std::vector<FarkasCgStep>& steps
    ) {
        const size_t nvars = base_rows[0].coeffs_dec.size();
        BN_CTX* ctx = BN_CTX_new();
        if (!ctx) return -9710;

        struct BnRow {
            std::vector<BIGNUM*> a;
            BIGNUM* b = nullptr;
        };
        std::vector<BnRow> rows;
        auto cleanup = [&]() {
            for (auto& r : rows) {
                for (BIGNUM* p : r.a) if (p) BN_free(p);
                if (r.b) BN_free(r.b);
            }
            BN_CTX_free(ctx);
        };

        for (const auto& r : base_rows) {
            BnRow br;
            br.a.assign(nvars, nullptr);
            for (size_t j = 0; j < nvars; ++j) {
                if (!parse_strict_int_bn(r.coeffs_dec[j], &br.a[j])) {
                    rows.push_back(std::move(br));
                    cleanup();
                    return -9716;
                }
            }
            if (!parse_strict_int_bn(r.rhs_dec, &br.b)) {
                rows.push_back(std::move(br));
                cleanup();
                return -9716;
            }
            rows.push_back(std::move(br));
        }

        BIGNUM* prod = BN_new();
        BIGNUM* rem = BN_new();
        BIGNUM* quot = BN_new();
        BIGNUM* one = BN_new();
        BN_one(one);

        int64_t final_rc = -9710;
        bool contradiction = false;

        for (const auto& st : steps) {
            if (st.row_weights.empty()) { final_rc = -9710; break; }
            BIGNUM* div_d = nullptr;
            if (!parse_strict_int_bn(st.cg_divisor_dec, &div_d)) { final_rc = -9716; break; }
            if (BN_is_zero(div_d) || BN_is_negative(div_d)) { BN_free(div_d); final_rc = -9710; break; }

            BnRow derived;
            derived.a.assign(nvars, nullptr);
            for (size_t j = 0; j < nvars; ++j) { derived.a[j] = BN_new(); BN_zero(derived.a[j]); }
            derived.b = BN_new();
            BN_zero(derived.b);

            bool step_err = false;
            int64_t err_code = -9710;
            bool any_pos = false;

            for (const auto& [idx, wstr] : st.row_weights) {
                if (idx >= rows.size()) { step_err = true; err_code = -9710; break; }
                BIGNUM* w = nullptr;
                if (!parse_strict_int_bn(wstr, &w)) { step_err = true; err_code = -9716; break; }
                if (BN_is_negative(w)) { BN_free(w); step_err = true; err_code = -9710; break; }
                if (!BN_is_zero(w)) any_pos = true;

                for (size_t j = 0; j < nvars; ++j) {
                    BN_mul(prod, w, rows[idx].a[j], ctx);
                    BN_add(derived.a[j], derived.a[j], prod);
                    if (BN_num_bits(derived.a[j]) > MAX_SAFE_BIGNUM_BITS) {
                        step_err = true; err_code = -9716; break;
                    }
                }
                if (!step_err) {
                    BN_mul(prod, w, rows[idx].b, ctx);
                    BN_add(derived.b, derived.b, prod);
                    if (BN_num_bits(derived.b) > MAX_SAFE_BIGNUM_BITS) {
                        step_err = true; err_code = -9716;
                    }
                }
                BN_free(w);
                if (step_err) break;
            }

            if (!step_err && !any_pos) { step_err = true; err_code = -9710; }

            if (!step_err && BN_cmp(div_d, one) > 0) {
                for (size_t j = 0; j < nvars; ++j) {
                    BN_div(quot, rem, derived.a[j], div_d, ctx);
                    if (!BN_is_zero(rem)) { step_err = true; err_code = -9710; break; }
                    BN_copy(derived.a[j], quot);
                }
                if (!step_err) {
                    BN_div(quot, rem, derived.b, div_d, ctx);
                    if (BN_is_negative(rem) && !BN_is_zero(rem)) {
                        BN_sub(quot, quot, one);
                    }
                    BN_copy(derived.b, quot);
                }
            }
            BN_free(div_d);

            if (step_err) {
                rows.push_back(std::move(derived));
                final_rc = err_code;
                contradiction = false;
                break;
            }

            bool all_zero = true;
            for (size_t j = 0; j < nvars; ++j) {
                if (!BN_is_zero(derived.a[j])) { all_zero = false; break; }
            }
            if (all_zero && BN_is_negative(derived.b) && !BN_is_zero(derived.b)) {
                contradiction = true;
            }
            rows.push_back(std::move(derived));
        }

        BN_free(prod);
        BN_free(rem);
        BN_free(quot);
        BN_free(one);
        cleanup();
        if (final_rc == -9716) return -9716;
        return contradiction ? 1 : -9710;
    }
};

// 3. SPARSE MULTIVARIATE POLYNOMIAL RING VERIFIER OVER Z AND Z/2^W Z (AL-CAP-0096)
enum class PolyOp : uint8_t { VAR = 0, CONST = 1, NEG = 2, ADD = 3, SUB = 4, MUL = 5 };
struct PolyRingNode { PolyOp op = PolyOp::CONST; uint32_t lhs = 0; uint32_t rhs = 0; uint64_t imm_u64 = 0; };

class AegisCertPolyRingVerifier {
public:
    using Monom = std::vector<std::pair<uint16_t, uint16_t>>;
    using PolyMap = std::map<Monom, uint64_t>;

    static bool neg_coeff(uint64_t c, uint8_t mod_bits, uint64_t mask, uint64_t& out) noexcept {
        if (mod_bits > 0) { out = (0ULL - c) & mask; return true; }
        if (static_cast<int64_t>(c) == INT64_MIN) return false;
        out = static_cast<uint64_t>(-static_cast<int64_t>(c));
        return true;
    }

    static int64_t add_term(PolyMap& dst, const Monom& m, uint64_t c, uint8_t mod_bits, uint64_t mask, size_t max_terms) {
        if (mod_bits > 0) c &= mask;
        if (c == 0) return 1;
        auto it = dst.find(m);
        if (it == dst.end()) {
            if (dst.size() >= max_terms) return -9735;
            dst.emplace(m, c);
            return 1;
        }
        if (mod_bits > 0) {
            const uint64_t s = (it->second + c) & mask;
            if (s == 0) dst.erase(it); else it->second = s;
            return 1;
        }
        int64_t sr = 0;
        if (__builtin_add_overflow(static_cast<int64_t>(it->second), static_cast<int64_t>(c), &sr)) return -9716;
        if (sr == 0) dst.erase(it); else it->second = static_cast<uint64_t>(sr);
        return 1;
    }

    static int64_t verify_polynomial_identity(
        const std::vector<PolyRingNode>& nodes, uint32_t lhs_idx, uint32_t rhs_idx,
        uint8_t mod_bits = 64, size_t max_terms = 4096, uint32_t max_degree = 64
    ) {
        if (mod_bits > 64 || nodes.empty() || lhs_idx >= nodes.size() || rhs_idx >= nodes.size()) return -9710;
        const uint64_t mask = (mod_bits == 64 || mod_bits == 0) ? ~uint64_t{0} : ((uint64_t{1} << mod_bits) - 1ULL);
        std::vector<PolyMap> memo(nodes.size());
        for (size_t i = 0; i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == PolyOp::VAR) {
                if (nd.lhs > 65535u) return -9710;
                memo[i][{{static_cast<uint16_t>(nd.lhs), 1u}}] = 1ULL & mask;
            } else if (nd.op == PolyOp::CONST) {
                const int64_t rc = add_term(memo[i], {}, nd.imm_u64, mod_bits, mask, max_terms);
                if (rc != 1) return rc;
            } else if (nd.op == PolyOp::NEG || nd.op == PolyOp::ADD || nd.op == PolyOp::SUB) {
                if (nd.lhs >= i || (nd.op != PolyOp::NEG && nd.rhs >= i)) return -9710;
                if (nd.op != PolyOp::NEG) memo[i] = memo[nd.lhs];
                const auto& src = (nd.op == PolyOp::NEG) ? memo[nd.lhs] : memo[nd.rhs];
                for (const auto& [m, c] : src) {
                    uint64_t vc = c;
                    if (nd.op != PolyOp::ADD && !neg_coeff(c, mod_bits, mask, vc)) return -9716;
                    const int64_t rc = add_term(memo[i], m, vc, mod_bits, mask, max_terms);
                    if (rc != 1) return rc;
                }
            } else if (nd.op == PolyOp::MUL) {
                if (nd.lhs >= i || nd.rhs >= i) return -9710;
                for (const auto& [m1, c1] : memo[nd.lhs]) {
                    for (const auto& [m2, c2] : memo[nd.rhs]) {
                        uint64_t pc = (mod_bits > 0) ? ((c1 * c2) & mask) : 0ULL;
                        if (mod_bits == 0) {
                            int64_t sr = 0;
                            if (__builtin_mul_overflow(static_cast<int64_t>(c1), static_cast<int64_t>(c2), &sr)) return -9716;
                            pc = static_cast<uint64_t>(sr);
                        }
                        Monom mm;
                        mm.reserve(m1.size() + m2.size());
                        size_t a = 0, b = 0;
                        uint32_t deg = 0;
                        while (a < m1.size() || b < m2.size()) {
                            if (b == m2.size() || (a < m1.size() && m1[a].first < m2[b].first)) { deg += m1[a].second; mm.push_back(m1[a++]); }
                            else if (a == m1.size() || m2[b].first < m1[a].first) { deg += m2[b].second; mm.push_back(m2[b++]); }
                            else { const uint32_t e = uint32_t{m1[a].second} + m2[b].second; deg += e; mm.push_back({m1[a].first, static_cast<uint16_t>(e)}); ++a; ++b; }
                            if (deg > max_degree) return -9735;
                        }
                        const int64_t rc = add_term(memo[i], mm, pc, mod_bits, mask, max_terms);
                        if (rc != 1) return rc;
                    }
                }
            } else return -9710;
        }
        PolyMap diff = memo[lhs_idx];
        for (const auto& [m, c] : memo[rhs_idx]) {
            uint64_t nc = 0;
            if (!neg_coeff(c, mod_bits, mask, nc)) return -9716;
            const int64_t rc = add_term(diff, m, nc, mod_bits, mask, max_terms);
            if (rc != 1) return rc;
        }
        return diff.empty() ? 1 : -9710;
    }
};

} // namespace Aegis::Cert

#endif // AEGISCERT_CORE_TCB_HPP_INCLUDED
