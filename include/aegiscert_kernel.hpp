// @doc_ref: DOC-117 | @work_order: AL-DEV-635 (AL-CAP-0074, AL-CAP-0076, AL-CAP-0077, AL-CAP-0078)
// ==============================================================================
// AEGISCERT PORTABLE ENVELOPE, QF_BV FRONTEND & LIFECYCLE ENGINE
// Wraps the < 1,000 LOC pure mathematical TCB (include/aegiscert_core_tcb.hpp) with:
//   3. Balanced S-Expression SMT-LIB2 Normalizer & Clean-Room QF_BV Circuit Compiler
//   4. Source-Level Counterexample Reproducer Emitter
//   5. Portable Offline .acert v1 Envelope (Ed25519 SovereignSig + Lifecycle + Composition)
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGISCERT_KERNEL_HPP_INCLUDED
#define AEGISCERT_KERNEL_HPP_INCLUDED

#include "aegiscert_core_tcb.hpp"
#include "aegiscert_metamath_tcb.hpp"
#include "aegiscert_packed_poly_nmod_tcb.hpp"

#include <openssl/evp.h>

#include <filesystem>
#include <fstream>
#include <functional>
#include <set>

namespace Aegis::Cert {

inline std::string sha256_file_hex(const std::filesystem::path& p) {
    std::ifstream f(p, std::ios::binary);
    std::ostringstream ss;
    ss << f.rdbuf();
    return sha256_hex(ss.str());
}
// ==============================================================================
// 3. BALANCED S-EXPRESSION DIALECT NORMALIZER & CLEAN-ROOM QF_BV CIRCUIT COMPILER
// ==============================================================================
struct Smt2Sexpr {
    bool is_atom = true;
    std::string atom;
    std::vector<Smt2Sexpr> list;
};

class AegisA3Smt2DialectNormalizer {
public:
    static bool parse_sexpr_forest(const std::string& text, std::vector<Smt2Sexpr>& out_forest) {
        out_forest.clear();
        std::vector<std::vector<Smt2Sexpr>> stack;
        stack.emplace_back();
        size_t i = 0;
        const size_t n = text.size();

        while (i < n) {
            const char c = text[i];
            if (c == ';') {
                while (i < n && text[i] != '\n') ++i;
                continue;
            }
            if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { ++i; continue; }
            if (c == '(') { stack.emplace_back(); ++i; continue; }
            if (c == ')') {
                if (stack.size() <= 1) return false;
                Smt2Sexpr node{};
                node.is_atom = false;
                node.list = std::move(stack.back());
                stack.pop_back();
                stack.back().push_back(std::move(node));
                ++i;
                continue;
            }
            if (c == '"') {
                const size_t s = i++;
                while (i < n) {
                    if (text[i] == '"') {
                        if (i + 1 < n && text[i + 1] == '"') { i += 2; continue; }
                        ++i;
                        break;
                    }
                    ++i;
                }
                stack.back().push_back(Smt2Sexpr{true, text.substr(s, i - s), {}});
                continue;
            }
            if (c == '|') {
                const size_t s = i++;
                while (i < n && text[i] != '|') ++i;
                if (i < n) ++i;
                stack.back().push_back(Smt2Sexpr{true, text.substr(s, i - s), {}});
                continue;
            }
            const size_t s = i;
            while (i < n) {
                const char tc = text[i];
                if (tc == ' ' || tc == '\t' || tc == '\r' || tc == '\n' ||
                    tc == '(' || tc == ')' || tc == ';' || tc == '"' || tc == '|') {
                    break;
                }
                ++i;
            }
            stack.back().push_back(Smt2Sexpr{true, text.substr(s, i - s), {}});
        }
        if (stack.size() != 1) return false;
        out_forest = std::move(stack.back());
        return true;
    }

    static Smt2Sexpr normalize_node(const Smt2Sexpr& node, int depth = 0, bool rewrite_z3_div_i = false) {
        if (node.is_atom || depth > 2048 || node.list.empty()) return node;
        if (node.list[0].is_atom) {
            const std::string& hd = node.list[0].atom;
            if (hd == "or") {
                if (node.list.size() == 1) return Smt2Sexpr{true, "false", {}};
                if (node.list.size() == 2) return normalize_node(node.list[1], depth + 1, rewrite_z3_div_i);
            } else if (hd == "and") {
                if (node.list.size() == 1) return Smt2Sexpr{true, "true", {}};
                if (node.list.size() == 2) return normalize_node(node.list[1], depth + 1, rewrite_z3_div_i);
            }
        }
        Smt2Sexpr out{};
        out.is_atom = false;
        out.list.reserve(node.list.size());
        for (size_t i = 0; i < node.list.size(); ++i) {
            Smt2Sexpr ch = normalize_node(node.list[i], depth + 1, rewrite_z3_div_i);
            if (i == 0 && rewrite_z3_div_i && ch.is_atom) {
                if (ch.atom == "bvsdiv_i") ch.atom = "bvsdiv";
                else if (ch.atom == "bvudiv_i") ch.atom = "bvudiv";
                else if (ch.atom == "bvsrem_i") ch.atom = "bvsrem";
                else if (ch.atom == "bvurem_i") ch.atom = "bvurem";
                else if (ch.atom == "bvsmod_i") ch.atom = "bvsmod";
            }
            out.list.push_back(std::move(ch));
        }
        return out;
    }

    static void serialize_node(const Smt2Sexpr& node, std::ostringstream& oss) {
        if (node.is_atom) { oss << node.atom; return; }
        oss << "(";
        for (size_t i = 0; i < node.list.size(); ++i) {
            if (i > 0) oss << " ";
            serialize_node(node.list[i], oss);
        }
        oss << ")";
    }

    static std::string normalize_z3_smt2_to_strict_smtlib2(const std::string& raw_smt2) {
        std::vector<Smt2Sexpr> forest;
        if (!parse_sexpr_forest(raw_smt2, forest)) return raw_smt2;
        std::ostringstream oss;
        for (const auto& top : forest) {
            serialize_node(normalize_node(top, 0, true), oss);
            oss << "\n";
        }
        return oss.str();
    }
};

class AegisCertQfBvCircuitCompiler {
public:
    static constexpr size_t kMaxDagNodes = 500000;
    static constexpr size_t kMaxBitWidth = 256;
    static constexpr int32_t kTrueLit = 3;
    static constexpr int32_t kFalseLit = -3;

    enum class ArrayNodeKind : uint8_t { SYM_BASE = 0, CONST_BASE = 1, STORE_NODE = 2, ITE_NODE = 3 };

    struct ArrayExprNode {
        ArrayNodeKind kind = ArrayNodeKind::SYM_BASE;
        int32_t sym_id = -1;
        int32_t left_arr = -1;
        int32_t right_arr = -1;
        int32_t cond_lit = kTrueLit;
        size_t idx_width = 0;
        size_t val_width = 0;
        std::vector<int32_t> idx_bits;
        std::vector<int32_t> val_bits;
    };

    struct Val {
        bool is_bool = false;
        bool is_array = false;
        size_t arr_idx_width = 0;
        size_t arr_val_width = 0;
        int32_t arr_node_id = -1;
        std::vector<int32_t> bits;
    };

    struct MacroDef {
        std::vector<std::string> param_names;
        Smt2Sexpr body;
    };

    using Env = std::unordered_map<std::string, Val>;

    AegisCertQfBvCircuitCompiler() {
        dag_.push_back({1, BoolGateOp::INPUT_VAR, 0, 0});
        dag_.push_back({2, BoolGateOp::NOT_OP, 1, 0});
        dag_.push_back({3, BoolGateOp::OR_OP, 1, 2});
        next_var_ = 4;
    }

    const std::unordered_map<std::string, std::vector<int32_t>>& symbol_input_bits() const noexcept {
        return symbol_bits_;
    }

    bool compile_smt2_block(const std::string& raw_smt2, std::vector<BoolAstNode>& out_dag, int32_t& out_root_lit) {
        std::vector<Smt2Sexpr> forest;
        if (!AegisA3Smt2DialectNormalizer::parse_sexpr_forest(raw_smt2, forest)) return false;

        Env global_env;
        int32_t conj_root = kTrueLit;
        bool saw_check_sat = false;
        std::vector<Smt2Sexpr> assert_exprs;

        for (const auto& cmd_raw : forest) {
            const Smt2Sexpr cmd = AegisA3Smt2DialectNormalizer::normalize_node(cmd_raw, 0, false);
            if (cmd.is_atom || cmd.list.empty() || !cmd.list[0].is_atom) return false;
            const std::string& op = cmd.list[0].atom;

            if (op == "set-logic") {
                if (cmd.list.size() == 2 && cmd.list[1].is_atom) {
                    const std::string& lg = cmd.list[1].atom;
                    if (lg != "QF_BV" && lg != "QF_ABV" && lg != "QF_AUFBV" && lg != "ALL") return false;
                }
                continue;
            }
            if (op == "set-info" || op == "set-option" || op == "get-model" || op == "exit") continue;
            if (op == "check-sat") { saw_check_sat = true; continue; }
            if (op == "declare-const" && cmd.list.size() == 3 && cmd.list[1].is_atom) {
                Val v{};
                if (!alloc_sort_inputs(cmd.list[2], v)) return false;
                if (!v.is_array) symbol_bits_[cmd.list[1].atom] = v.bits;
                global_env[cmd.list[1].atom] = std::move(v);
                continue;
            }
            if (op == "declare-fun" && cmd.list.size() == 4 && cmd.list[1].is_atom) {
                if (cmd.list[2].is_atom || !cmd.list[2].list.empty()) return false;
                Val v{};
                if (!alloc_sort_inputs(cmd.list[3], v)) return false;
                if (!v.is_array) symbol_bits_[cmd.list[1].atom] = v.bits;
                global_env[cmd.list[1].atom] = std::move(v);
                continue;
            }
            if (op == "define-fun" && cmd.list.size() == 5 && cmd.list[1].is_atom && !cmd.list[2].is_atom) {
                MacroDef m{};
                for (const auto& prm : cmd.list[2].list) {
                    if (prm.is_atom || prm.list.size() != 2 || !prm.list[0].is_atom) return false;
                    if (!is_supported_sort(prm.list[1])) return false;
                    m.param_names.push_back(prm.list[0].atom);
                }
                if (!is_supported_sort(cmd.list[3])) return false;
                m.body = cmd.list[4];
                macros_[cmd.list[1].atom] = std::move(m);
                continue;
            }
            if (op == "assert" && cmd.list.size() == 2) {
                assert_exprs.push_back(cmd.list[1]);
                continue;
            }
            return false;
        }

        std::vector<bool> assert_done(assert_exprs.size(), false);

        // Precondition bit-narrowing pre-pass: evaluate top-level assertions that strictly entail
        // 0 <=_u sym <=_u U first into conj_root, then zero provably-zero upper bits in global_env.
        {
            std::unordered_map<std::string, uint64_t> u_hi, s_hi;
            std::set<std::string> s_nonneg;
            std::vector<size_t> bound_assert_idxs;
            for (size_t i = 0; i < assert_exprs.size(); ++i) {
                std::unordered_map<std::string, uint64_t> loc_u, loc_s;
                std::set<std::string> loc_nn;
                std::unordered_map<std::string, const Smt2Sexpr*> let_map;
                std::set<const Smt2Sexpr*> visited;
                collect_entailed_bounds(assert_exprs[i], let_map, visited, loc_u, loc_s, loc_nn, 0);
                if (!loc_u.empty() || !loc_s.empty() || !loc_nn.empty()) {
                    bound_assert_idxs.push_back(i);
                    for (const auto& [k, v] : loc_u) {
                        auto it = u_hi.find(k);
                        if (it == u_hi.end() || v < it->second) u_hi[k] = v;
                    }
                    for (const auto& [k, v] : loc_s) {
                        auto it = s_hi.find(k);
                        if (it == s_hi.end() || v < it->second) s_hi[k] = v;
                    }
                    for (const auto& k : loc_nn) s_nonneg.insert(k);
                }
            }
            for (size_t idx : bound_assert_idxs) {
                Val av{};
                if (!eval_expr(assert_exprs[idx], global_env, av, 0) || !av.is_bool || av.is_array || av.bits.size() != 1) {
                    return false;
                }
                conj_root = mk_and(conj_root, av.bits[0]);
                if (aborted_) return false;
                assert_done[idx] = true;
            }
            for (auto& [sym, gv] : global_env) {
                if (gv.is_bool || gv.is_array || gv.bits.size() != 64) continue;
                uint64_t bound = ~uint64_t{0};
                const auto uit = u_hi.find(sym);
                if (uit != u_hi.end()) bound = std::min(bound, uit->second);
                if (s_nonneg.find(sym) != s_nonneg.end()) {
                    const auto sit = s_hi.find(sym);
                    if (sit != s_hi.end()) bound = std::min(bound, sit->second);
                }
                if (bound < (uint64_t{1} << 63)) {
                    const size_t active_w = (bound == 0ULL) ? 0u : static_cast<size_t>(64 - __builtin_clzll(bound));
                    for (size_t b = active_w; b < 64u; ++b) gv.bits[b] = kFalseLit;
                }
            }
        }

        // Leibniz congruence pre-pass: evaluate acyclic defining equations (= sym rhs) first,
        // binding symbol_bits_[sym] == rhs in conj_root and sharing rhs wire vectors downstream.
        struct DefCand {
            size_t idx = 0;
            std::string sym;
            std::set<std::string> deps;
        };
        std::unordered_map<std::string, size_t> def_counts;
        std::vector<DefCand> cands;
        for (size_t i = 0; i < assert_exprs.size(); ++i) {
            if (assert_done[i]) continue;
            std::string sym;
            std::set<std::string> deps;
            if (extract_acyclic_sym_def(assert_exprs[i], sym, deps) && sym.rfind("PO_", 0) != 0) {
                ++def_counts[sym];
                cands.push_back({i, std::move(sym), std::move(deps)});
            }
        }
        std::set<std::string> pending_defs;
        std::vector<DefCand> unique_cands;
        for (auto& c : cands) {
            if (def_counts[c.sym] == 1) {
                pending_defs.insert(c.sym);
                unique_cands.push_back(std::move(c));
            }
        }
        bool progress = true;
        while (progress && !pending_defs.empty()) {
            progress = false;
            for (const auto& c : unique_cands) {
                if (assert_done[c.idx]) continue;
                bool blocked = false;
                for (const auto& d : c.deps) {
                    if (pending_defs.find(d) != pending_defs.end()) { blocked = true; break; }
                }
                if (blocked) continue;
                Val rhs_v{};
                if (!eval_def_rhs(assert_exprs[c.idx], global_env, rhs_v)) return false;
                const auto git = global_env.find(c.sym);
                if (git == global_env.end() || git->second.is_array || rhs_v.is_array ||
                    git->second.is_bool != rhs_v.is_bool || git->second.bits.size() != rhs_v.bits.size()) {
                    return false;
                }
                const int32_t eq_lit = rhs_v.is_bool ? mk_iff(git->second.bits[0], rhs_v.bits[0]) : bv_eq(git->second.bits, rhs_v.bits);
                conj_root = mk_and(conj_root, eq_lit);
                if (aborted_) return false;
                git->second = std::move(rhs_v);
                assert_done[c.idx] = true;
                pending_defs.erase(c.sym);
                progress = true;
            }
        }

        for (size_t i = 0; i < assert_exprs.size(); ++i) {
            if (assert_done[i]) continue;
            Val av{};
            if (!eval_expr(assert_exprs[i], global_env, av, 0) || !av.is_bool || av.is_array || av.bits.size() != 1) return false;
            conj_root = mk_and(conj_root, av.bits[0]);
            if (aborted_) return false;
        }

        if (!saw_check_sat || aborted_) return false;
        out_dag = dag_;
        out_root_lit = conj_root;
        return true;
    }

private:
    std::vector<BoolAstNode> dag_;
    int32_t next_var_ = 4;
    int32_t next_sym_arr_id_ = 0;
    bool aborted_ = false;
    std::unordered_map<uint64_t, int32_t> gate_memo_;
    std::unordered_map<std::string, MacroDef> macros_;
    std::unordered_map<std::string, std::vector<int32_t>> symbol_bits_;
    std::vector<ArrayExprNode> array_nodes_;
    std::unordered_map<int32_t, std::vector<std::pair<std::vector<int32_t>, std::vector<int32_t>>>> sym_array_reads_;
    std::map<std::pair<std::vector<int32_t>, std::vector<int32_t>>, std::vector<int32_t>> mul_memo_;
    std::map<std::pair<std::vector<int32_t>, std::vector<int32_t>>, std::pair<std::vector<int32_t>, std::vector<int32_t>>> udivrem_memo_;
    std::map<std::pair<std::string, std::vector<int32_t>>, std::vector<int32_t>> div0_uf_memo_;

    static uint64_t pack_gate_key(BoolGateOp op, int32_t a, int32_t b) noexcept {
        const uint64_t u_op = static_cast<uint64_t>(static_cast<uint8_t>(op));
        const uint64_t u_a = static_cast<uint64_t>(static_cast<uint32_t>(a));
        const uint64_t u_b = static_cast<uint64_t>(static_cast<uint32_t>(b));
        return (u_op << 58) ^ (u_a << 29) ^ u_b ^ (u_a >> 17);
    }

    int32_t new_input_var() {
        if (dag_.size() >= kMaxDagNodes) { aborted_ = true; return kFalseLit; }
        const int32_t v = next_var_++;
        dag_.push_back({v, BoolGateOp::INPUT_VAR, 0, 0});
        return v;
    }

    int32_t emit_gate(BoolGateOp op, int32_t a, int32_t b) {
        if (aborted_) return kFalseLit;
        if (dag_.size() >= kMaxDagNodes) { aborted_ = true; return kFalseLit; }
        const uint64_t key = pack_gate_key(op, a, b);
        const auto it = gate_memo_.find(key);
        if (it != gate_memo_.end()) {
            const int32_t cand = it->second;
            const auto& n = dag_[static_cast<size_t>(cand - 1)];
            if (n.op == op && n.left_var == a && n.right_var == b) return cand;
        }
        const int32_t g = next_var_++;
        dag_.push_back({g, op, a, b});
        gate_memo_[key] = g;
        return g;
    }

    static int32_t mk_not(int32_t a) noexcept { return -a; }

    int32_t mk_and(int32_t a, int32_t b) {
        if (a == kFalseLit || b == kFalseLit) return kFalseLit;
        if (a == kTrueLit) return b;
        if (b == kTrueLit) return a;
        if (a == b) return a;
        if (a == -b) return kFalseLit;
        if (a > b) std::swap(a, b);
        return emit_gate(BoolGateOp::AND_OP, a, b);
    }

    int32_t mk_or(int32_t a, int32_t b) {
        if (a == kTrueLit || b == kTrueLit) return kTrueLit;
        if (a == kFalseLit) return b;
        if (b == kFalseLit) return a;
        if (a == b) return a;
        if (a == -b) return kTrueLit;
        if (a > b) std::swap(a, b);
        return emit_gate(BoolGateOp::OR_OP, a, b);
    }

    int32_t mk_xor(int32_t a, int32_t b) {
        if (a == kFalseLit) return b;
        if (b == kFalseLit) return a;
        if (a == kTrueLit) return -b;
        if (b == kTrueLit) return -a;
        if (a == b) return kFalseLit;
        if (a == -b) return kTrueLit;
        if (a > b) std::swap(a, b);
        return emit_gate(BoolGateOp::XOR_OP, a, b);
    }

    int32_t mk_iff(int32_t a, int32_t b) { return -mk_xor(a, b); }

    int32_t mk_ite_bit(int32_t c, int32_t t, int32_t e) {
        if (c == kTrueLit) return t;
        if (c == kFalseLit) return e;
        if (t == e) return t;
        if (t == kTrueLit && e == kFalseLit) return c;
        if (t == kFalseLit && e == kTrueLit) return -c;
        return mk_or(mk_and(c, t), mk_and(-c, e));
    }

    std::vector<int32_t> mk_ite_bv(int32_t c, const std::vector<int32_t>& t, const std::vector<int32_t>& e) {
        std::vector<int32_t> out(t.size(), kFalseLit);
        for (size_t i = 0; i < t.size(); ++i) out[i] = mk_ite_bit(c, t[i], e[i]);
        return out;
    }

    int32_t bv_eq(const std::vector<int32_t>& a, const std::vector<int32_t>& b) {
        int32_t eq = kTrueLit;
        for (size_t i = 0; i < a.size(); ++i) eq = mk_and(eq, mk_iff(a[i], b[i]));
        return eq;
    }

    static bool parse_uint_size(const std::string& s, size_t& out) {
        if (s.empty()) return false;
        size_t v = 0;
        for (char c : s) {
            if (c < '0' || c > '9') return false;
            v = v * 10u + static_cast<size_t>(c - '0');
            if (v > 65536u) return false;
        }
        out = v;
        return true;
    }

    static bool parse_sort(const Smt2Sexpr& s, bool& is_bool, size_t& width) {
        if (s.is_atom && s.atom == "Bool") { is_bool = true; width = 1; return true; }
        if (!s.is_atom && s.list.size() == 3 && s.list[0].is_atom && s.list[0].atom == "_" &&
            s.list[1].is_atom && s.list[1].atom == "BitVec" && s.list[2].is_atom) {
            size_t w = 0;
            if (!parse_uint_size(s.list[2].atom, w) || w == 0 || w > kMaxBitWidth) return false;
            is_bool = false;
            width = w;
            return true;
        }
        return false;
    }

    static bool parse_array_sort(const Smt2Sexpr& s, size_t& idx_w, size_t& val_w) {
        if (s.is_atom || s.list.size() != 3 || !s.list[0].is_atom || s.list[0].atom != "Array") return false;
        bool ib = false, vb = false;
        return parse_sort(s.list[1], ib, idx_w) && !ib && parse_sort(s.list[2], vb, val_w) && !vb;
    }

    static bool is_supported_sort(const Smt2Sexpr& s) {
        bool ib = false; size_t w = 0, vw = 0;
        return parse_sort(s, ib, w) || parse_array_sort(s, w, vw);
    }

    int32_t push_array_node(ArrayExprNode nd) {
        if (array_nodes_.size() >= 65536u) { aborted_ = true; return -1; }
        const int32_t id = static_cast<int32_t>(array_nodes_.size());
        array_nodes_.push_back(std::move(nd));
        return id;
    }

    bool alloc_sort_inputs(const Smt2Sexpr& s, Val& out) {
        bool is_b = false; size_t w = 0;
        if (parse_sort(s, is_b, w)) {
            out = Val{};
            out.is_bool = is_b;
            out.bits.resize(w);
            for (size_t i = 0; i < w; ++i) out.bits[i] = new_input_var();
            return !aborted_;
        }
        size_t kw = 0, vw = 0;
        if (parse_array_sort(s, kw, vw)) {
            ArrayExprNode nd{};
            nd.kind = ArrayNodeKind::SYM_BASE;
            nd.sym_id = next_sym_arr_id_++;
            nd.idx_width = kw;
            nd.val_width = vw;
            out = Val{false, true, kw, vw, push_array_node(std::move(nd)), {}};
            return !aborted_;
        }
        return false;
    }

    std::vector<int32_t> eval_array_select(int32_t arr_id, const std::vector<int32_t>& query_idx, int depth) {
        if (aborted_ || arr_id < 0 || static_cast<size_t>(arr_id) >= array_nodes_.size() || depth > 512) {
            aborted_ = true;
            return {};
        }
        const ArrayExprNode nd = array_nodes_[static_cast<size_t>(arr_id)];
        if (nd.kind == ArrayNodeKind::CONST_BASE) {
            return nd.val_bits;
        }
        if (nd.kind == ArrayNodeKind::SYM_BASE) {
            auto& reads = sym_array_reads_[nd.sym_id];
            for (const auto& [prev_q, prev_v] : reads) {
                if (prev_q == query_idx) return prev_v;
            }
            std::vector<int32_t> fresh(nd.val_width);
            for (size_t i = 0; i < nd.val_width; ++i) fresh[i] = new_input_var();
            std::vector<int32_t> acc = fresh;
            for (int r = static_cast<int>(reads.size()) - 1; r >= 0; --r) {
                const int32_t eq = bv_eq(query_idx, reads[static_cast<size_t>(r)].first);
                acc = mk_ite_bv(eq, reads[static_cast<size_t>(r)].second, acc);
            }
            reads.push_back({query_idx, fresh});
            return acc;
        }
        if (nd.kind == ArrayNodeKind::STORE_NODE) {
            const int32_t eq = bv_eq(query_idx, nd.idx_bits);
            if (eq == kTrueLit) return nd.val_bits;
            const auto miss_val = eval_array_select(nd.left_arr, query_idx, depth + 1);
            if (eq == kFalseLit) return miss_val;
            return mk_ite_bv(eq, nd.val_bits, miss_val);
        }
        const auto t_val = eval_array_select(nd.left_arr, query_idx, depth + 1);
        const auto e_val = eval_array_select(nd.right_arr, query_idx, depth + 1);
        return mk_ite_bv(nd.cond_lit, t_val, e_val);
    }

    static bool is_const_bv(const std::vector<int32_t>& bits) noexcept {
        for (int32_t l : bits) {
            if (l != kTrueLit && l != kFalseLit) return false;
        }
        return !bits.empty();
    }

    static bool extract_u64_const(const std::vector<int32_t>& bits, uint64_t& out) noexcept {
        if (bits.size() != 64 || !is_const_bv(bits)) return false;
        uint64_t v = 0;
        for (size_t i = 0; i < 64; ++i) {
            if (bits[i] == kTrueLit) v |= (uint64_t{1} << i);
        }
        out = v;
        return true;
    }

    static std::vector<int32_t> make_u64_const_bits(uint64_t v) {
        std::vector<int32_t> out(64, kFalseLit);
        for (size_t i = 0; i < 64; ++i) {
            if ((v >> i) & 1ULL) out[i] = kTrueLit;
        }
        return out;
    }

    static bool parse_decimal_bv_const(const std::string& dec_digits, size_t width, std::vector<int32_t>& out_bits) {
        if (dec_digits.empty() || width == 0 || width > kMaxBitWidth) return false;
        const size_t nwords = (width + 31u) / 32u;
        std::vector<uint32_t> words(nwords, 0u);
        for (char c : dec_digits) {
            if (c < '0' || c > '9') return false;
            uint64_t carry = static_cast<uint64_t>(c - '0');
            for (size_t w = 0; w < nwords; ++w) {
                const uint64_t cur = static_cast<uint64_t>(words[w]) * 10ULL + carry;
                words[w] = static_cast<uint32_t>(cur & 0xFFFFFFFFULL);
                carry = cur >> 32u;
            }
        }
        out_bits.resize(width);
        for (size_t i = 0; i < width; ++i) {
            const uint32_t bit = (words[i / 32u] >> (i % 32u)) & 1u;
            out_bits[i] = bit ? kTrueLit : kFalseLit;
        }
        return true;
    }

    std::pair<std::vector<int32_t>, int32_t> bv_add_carry(
        const std::vector<int32_t>& a,
        const std::vector<int32_t>& b,
        int32_t cin
    ) {
        const size_t w = a.size();
        std::vector<int32_t> sum(w, kFalseLit);
        int32_t c = cin;
        for (size_t i = 0; i < w; ++i) {
            const int32_t axb = mk_xor(a[i], b[i]);
            sum[i] = mk_xor(axb, c);
            c = mk_or(mk_and(a[i], b[i]), mk_and(c, axb));
        }
        return {std::move(sum), c};
    }

    std::vector<int32_t> bv_not(const std::vector<int32_t>& a) {
        std::vector<int32_t> r(a.size());
        for (size_t i = 0; i < a.size(); ++i) r[i] = -a[i];
        return r;
    }

    std::vector<int32_t> bv_neg(const std::vector<int32_t>& a) {
        const std::vector<int32_t> zero(a.size(), kFalseLit);
        return bv_add_carry(bv_not(a), zero, kTrueLit).first;
    }

    std::vector<int32_t> bv_sub(const std::vector<int32_t>& a, const std::vector<int32_t>& b) {
        return bv_add_carry(a, bv_not(b), kTrueLit).first;
    }

    int32_t bv_ult(const std::vector<int32_t>& a, const std::vector<int32_t>& b) {
        return -bv_add_carry(a, bv_not(b), kTrueLit).second;
    }

    int32_t bv_slt(const std::vector<int32_t>& a, const std::vector<int32_t>& b) {
        std::vector<int32_t> sa = a, sb = b;
        sa.back() = -sa.back();
        sb.back() = -sb.back();
        return bv_ult(sa, sb);
    }

    // Symmetric Constant + Canonical Signed-Digit (CSD) Shift-Add Multiplier (AL-CAP-0096)
    // Reduces (-1 * x) -> bv_neg(x) (1 adder vs 64) and arbitrary constants via minimal signed shifts.
    std::vector<int32_t> bv_mul(const std::vector<int32_t>& a, const std::vector<int32_t>& b) {
        const size_t w = a.size();
        const auto mkey = (a <= b) ? std::make_pair(a, b) : std::make_pair(b, a);
        const auto mit = mul_memo_.find(mkey);
        if (mit != mul_memo_.end()) return mit->second;

        if (!is_const_bv(b) && is_const_bv(a)) return bv_mul(b, a);
        std::vector<int32_t> acc(w, kFalseLit);
        if (is_const_bv(b)) {
            int carry = 0;
            for (size_t i = 0; i < w; ++i) {
                const int bi = (b[i] == kTrueLit) ? 1 : 0;
                const int s = bi + carry;
                int digit = 0;
                if (s == 0) {
                    carry = 0;
                } else if (s == 2) {
                    carry = 1;
                } else {
                    const int next_bi = (i + 1 < w && b[i + 1] == kTrueLit) ? 1 : 0;
                    if (next_bi == 1) { digit = -1; carry = 1; }
                    else { digit = 1; carry = 0; }
                }
                if (digit != 0) {
                    std::vector<int32_t> shifted(w, kFalseLit);
                    for (size_t j = 0; j + i < w; ++j) shifted[j + i] = a[j];
                    acc = (digit > 0) ? bv_add_carry(acc, shifted, kFalseLit).first : bv_sub(acc, shifted);
                    if (aborted_) break;
                }
            }
            if (!aborted_) mul_memo_[mkey] = acc;
            return acc;
        }
        for (size_t i = 0; i < w; ++i) {
            if (b[i] == kFalseLit) continue;
            std::vector<int32_t> term(w, kFalseLit);
            for (size_t j = 0; j + i < w; ++j) term[j + i] = mk_and(a[j], b[i]);
            acc = bv_add_carry(acc, term, kFalseLit).first;
            if (aborted_) break;
        }
        if (!aborted_) mul_memo_[mkey] = acc;
        return acc;
    }

    // Rocq-proven constant signed/unsigned multiplication overflow/underflow comparator lowering
    // (const_pos_smul_bounds_soundness in AegisCertSoundness.v): replaces 128x128 multipliers with 1 comparator!
    bool try_eval_const_mul_ovfl(const std::string& fn, const Val& va, const Val& vb, Val& out_val) {
        if (va.is_bool || vb.is_bool || va.is_array || vb.is_array || va.bits.size() != 64 || vb.bits.size() != 64) {
            return false;
        }
        uint64_t c_u64 = 0;
        const std::vector<int32_t>* x_ptr = nullptr;
        if (extract_u64_const(vb.bits, c_u64)) {
            x_ptr = &va.bits;
        } else if (extract_u64_const(va.bits, c_u64)) {
            x_ptr = &vb.bits;
        } else {
            return false;
        }
        const auto& x = *x_ptr;
        if (fn == "bvumul_noovfl") {
            if (c_u64 == 0) { out_val = {true, false, 0, 0, -1, {kTrueLit}}; return true; }
            const uint64_t hi = ~uint64_t{0} / c_u64;
            out_val = {true, false, 0, 0, -1, {-bv_ult(make_u64_const_bits(hi), x)}};
            return !aborted_;
        }
        const int64_t c_s = static_cast<int64_t>(c_u64);
        if (fn == "bvsmul_noovfl") {
            if (c_s == 0) { out_val = {true, false, 0, 0, -1, {kTrueLit}}; return true; }
            if (c_s > 0) {
                const uint64_t hi = 0x7FFFFFFFFFFFFFFFULL / static_cast<uint64_t>(c_s);
                out_val = {true, false, 0, 0, -1, {-bv_slt(make_u64_const_bits(hi), x)}};
                return !aborted_;
            }
            const uint64_t d = 0ULL - c_u64;
            const uint64_t lo = 0ULL - (0x7FFFFFFFFFFFFFFFULL / d);
            out_val = {true, false, 0, 0, -1, {-bv_slt(x, make_u64_const_bits(lo))}};
            return !aborted_;
        }
        if (fn == "bvsmul_noudfl") {
            if (c_s == 0 || c_s == -1) { out_val = {true, false, 0, 0, -1, {kTrueLit}}; return true; }
            if (c_s > 0) {
                const uint64_t lo = 0ULL - (0x8000000000000000ULL / static_cast<uint64_t>(c_s));
                out_val = {true, false, 0, 0, -1, {-bv_slt(x, make_u64_const_bits(lo))}};
                return !aborted_;
            }
            const uint64_t d = 0ULL - c_u64;
            const uint64_t hi = 0x8000000000000000ULL / d;
            out_val = {true, false, 0, 0, -1, {-bv_slt(make_u64_const_bits(hi), x)}};
            return !aborted_;
        }
        return false;
    }

    std::vector<int32_t> bv_shift(const std::vector<int32_t>& a, const std::vector<int32_t>& b, int mode) {
        const size_t w = a.size();
        const int32_t fill = (mode == 2) ? a.back() : kFalseLit;
        std::vector<int32_t> cur = a;
        size_t stage = 0;
        while ((size_t{1} << stage) < w && stage < b.size()) {
            const size_t sh = (size_t{1} << stage);
            std::vector<int32_t> shifted(w, fill);
            if (mode == 0) { for (size_t i = sh; i < w; ++i) shifted[i] = cur[i - sh]; }
            else { for (size_t i = 0; i + sh < w; ++i) shifted[i] = cur[i + sh]; }
            cur = mk_ite_bv(b[stage], shifted, cur);
            ++stage;
        }
        std::vector<int32_t> w_bv;
        parse_decimal_bv_const(std::to_string(w), w, w_bv);
        const int32_t ge_w = -bv_ult(b, w_bv);
        return mk_ite_bv(ge_w, std::vector<int32_t>(w, fill), cur);
    }

    std::pair<std::vector<int32_t>, std::vector<int32_t>> bv_udivrem(
        const std::vector<int32_t>& a,
        const std::vector<int32_t>& b
    ) {
        const size_t w = a.size();
        if (is_const_bv(b)) {
            int one_cnt = 0;
            size_t sh = 0;
            for (size_t i = 0; i < w; ++i) {
                if (b[i] == kTrueLit) { ++one_cnt; sh = i; }
            }
            if (one_cnt == 0) return {std::vector<int32_t>(w, kTrueLit), a};
            if (one_cnt == 1) {
                std::vector<int32_t> quot(w, kFalseLit), rem(w, kFalseLit);
                for (size_t i = 0; i + sh < w; ++i) quot[i] = a[i + sh];
                for (size_t i = 0; i < sh; ++i) rem[i] = a[i];
                return {std::move(quot), std::move(rem)};
            }
        }
        const auto dkey = std::make_pair(a, b);
        const auto dit = udivrem_memo_.find(dkey);
        if (dit != udivrem_memo_.end()) return dit->second;

        size_t wa = w;
        while (wa > 0 && a[wa - 1] == kFalseLit) --wa;
        size_t wb = w;
        while (wb > 0 && b[wb - 1] == kFalseLit) --wb;
        if (wb == 0) return {std::vector<int32_t>(w, kTrueLit), a};

        int32_t b_zero = kTrueLit;
        for (size_t i = 0; i < wb; ++i) b_zero = mk_and(b_zero, -b[i]);

        std::vector<int32_t> quot_nz(w, kFalseLit), rem_lo(wb, kFalseLit);
        std::vector<int32_t> b_ext(wb + 1, kFalseLit);
        for (size_t i = 0; i < wb; ++i) b_ext[i] = b[i];
        const std::vector<int32_t> not_b_ext = bv_not(b_ext);

        for (int i = static_cast<int>(wa) - 1; i >= 0; --i) {
            std::vector<int32_t> r_sh(wb + 1, kFalseLit);
            r_sh[0] = a[static_cast<size_t>(i)];
            for (size_t k = 0; k < wb; ++k) r_sh[k + 1] = rem_lo[k];
            const auto [diff, cout] = bv_add_carry(r_sh, not_b_ext, kTrueLit);
            quot_nz[static_cast<size_t>(i)] = cout;
            for (size_t k = 0; k < wb; ++k) rem_lo[k] = mk_ite_bit(cout, diff[k], r_sh[k]);
            if (aborted_) break;
        }

        std::vector<int32_t> rem_nz(w, kFalseLit);
        for (size_t k = 0; k < wb; ++k) rem_nz[k] = rem_lo[k];

        auto res = std::make_pair(
            mk_ite_bv(b_zero, std::vector<int32_t>(w, kTrueLit), quot_nz),
            mk_ite_bv(b_zero, a, rem_nz)
        );
        if (!aborted_) udivrem_memo_[dkey] = res;
        return res;
    }

    static bool parse_bv64_const_sexpr(const Smt2Sexpr& s, uint64_t& out_u) {
        if (s.is_atom) {
            if (s.atom.size() == 18 && s.atom[0] == '#' && s.atom[1] == 'x') {
                uint64_t v = 0;
                for (size_t i = 2; i < 18; ++i) {
                    const char c = s.atom[i];
                    uint64_t nib = 0;
                    if (c >= '0' && c <= '9') nib = static_cast<uint64_t>(c - '0');
                    else if (c >= 'a' && c <= 'f') nib = static_cast<uint64_t>(10 + (c - 'a'));
                    else if (c >= 'A' && c <= 'F') nib = static_cast<uint64_t>(10 + (c - 'A'));
                    else return false;
                    v = (v << 4) | nib;
                }
                out_u = v;
                return true;
            }
            return false;
        }
        if (s.list.size() == 3 && s.list[0].is_atom && s.list[0].atom == "_" &&
            s.list[1].is_atom && s.list[1].atom.rfind("bv", 0) == 0 &&
            s.list[2].is_atom && s.list[2].atom == "64") {
            const std::string dec = s.list[1].atom.substr(2);
            if (dec.empty()) return false;
            uint64_t v = 0;
            for (char c : dec) {
                if (c < '0' || c > '9') return false;
                const uint64_t d = static_cast<uint64_t>(c - '0');
                if (v > (~uint64_t{0} - d) / 10ULL) return false;
                v = v * 10ULL + d;
            }
            out_u = v;
            return true;
        }
        return false;
    }

    static bool is_bv64_const_val(const Smt2Sexpr& s, uint64_t expected) {
        uint64_t v = 0;
        return parse_bv64_const_sexpr(s, v) && v == expected;
    }

    void collect_entailed_bounds(
        const Smt2Sexpr& e,
        std::unordered_map<std::string, const Smt2Sexpr*>& let_map,
        std::set<const Smt2Sexpr*>& visited,
        std::unordered_map<std::string, uint64_t>& u_hi,
        std::unordered_map<std::string, uint64_t>& s_hi,
        std::set<std::string>& s_nonneg,
        int depth
    ) const {
        if (depth > 1536) return;
        if (e.is_atom) {
            const auto it = let_map.find(e.atom);
            if (it != let_map.end() && visited.insert(it->second).second) {
                collect_entailed_bounds(*it->second, let_map, visited, u_hi, s_hi, s_nonneg, depth + 1);
            }
            return;
        }
        if (e.list.empty() || !e.list[0].is_atom) return;
        const std::string& hd = e.list[0].atom;

        if (hd == "let" && e.list.size() == 3 && !e.list[1].is_atom) {
            std::vector<std::pair<std::string, const Smt2Sexpr*>> saved;
            std::vector<std::string> added;
            for (const auto& b : e.list[1].list) {
                if (!b.is_atom && b.list.size() == 2 && b.list[0].is_atom) {
                    const auto it = let_map.find(b.list[0].atom);
                    if (it != let_map.end()) saved.emplace_back(it->first, it->second);
                    else added.push_back(b.list[0].atom);
                    let_map[b.list[0].atom] = &b.list[1];
                }
            }
            collect_entailed_bounds(e.list[2], let_map, visited, u_hi, s_hi, s_nonneg, depth + 1);
            for (const auto& k : added) let_map.erase(k);
            for (const auto& kv : saved) let_map[kv.first] = kv.second;
            return;
        }
        if (hd == "and") {
            for (size_t i = 1; i < e.list.size(); ++i) {
                collect_entailed_bounds(e.list[i], let_map, visited, u_hi, s_hi, s_nonneg, depth + 1);
            }
            return;
        }
        if (hd == "distinct" && e.list.size() == 3) {
            const Smt2Sexpr* ite_node = nullptr;
            if (is_bv64_const_val(e.list[2], 0ULL)) ite_node = &e.list[1];
            else if (is_bv64_const_val(e.list[1], 0ULL)) ite_node = &e.list[2];
            if (ite_node && !ite_node->is_atom && ite_node->list.size() == 4 &&
                ite_node->list[0].is_atom && ite_node->list[0].atom == "ite" &&
                is_bv64_const_val(ite_node->list[2], 1ULL) && is_bv64_const_val(ite_node->list[3], 0ULL)) {
                collect_entailed_bounds(ite_node->list[1], let_map, visited, u_hi, s_hi, s_nonneg, depth + 1);
            }
            return;
        }
        if (e.list.size() == 3) {
            auto is_global_bv64 = [&](const Smt2Sexpr& n, std::string& out_s) -> bool {
                if (!n.is_atom || let_map.find(n.atom) != let_map.end()) return false;
                const auto sit = symbol_bits_.find(n.atom);
                if (sit == symbol_bits_.end() || sit->second.size() != 64u) return false;
                out_s = n.atom;
                return true;
            };
            std::string sym;
            uint64_t c = 0;
            if ((hd == "bvule" && is_global_bv64(e.list[1], sym) && parse_bv64_const_sexpr(e.list[2], c)) ||
                (hd == "bvuge" && parse_bv64_const_sexpr(e.list[1], c) && is_global_bv64(e.list[2], sym))) {
                auto it = u_hi.find(sym);
                if (it == u_hi.end() || c < it->second) u_hi[sym] = c;
            } else if (hd == "bvult" && is_global_bv64(e.list[1], sym) && parse_bv64_const_sexpr(e.list[2], c) && c > 0ULL) {
                const uint64_t cm1 = c - 1ULL;
                auto it = u_hi.find(sym);
                if (it == u_hi.end() || cm1 < it->second) u_hi[sym] = cm1;
            } else if ((hd == "bvsge" && is_global_bv64(e.list[1], sym) && is_bv64_const_val(e.list[2], 0ULL)) ||
                       (hd == "bvsle" && is_bv64_const_val(e.list[1], 0ULL) && is_global_bv64(e.list[2], sym))) {
                s_nonneg.insert(sym);
            } else if (((hd == "bvsle" && is_global_bv64(e.list[1], sym) && parse_bv64_const_sexpr(e.list[2], c)) ||
                        (hd == "bvsge" && parse_bv64_const_sexpr(e.list[1], c) && is_global_bv64(e.list[2], sym))) &&
                       c <= 0x7FFFFFFFFFFFFFFFULL) {
                auto it = s_hi.find(sym);
                if (it == s_hi.end() || c < it->second) s_hi[sym] = c;
            } else if (hd == "bvslt" && is_global_bv64(e.list[1], sym) && parse_bv64_const_sexpr(e.list[2], c) &&
                       c >= 1ULL && c <= 0x8000000000000000ULL) {
                const uint64_t cm1 = c - 1ULL;
                auto it = s_hi.find(sym);
                if (it == s_hi.end() || cm1 < it->second) s_hi[sym] = cm1;
            }
        }
    }

    void collect_free_syms(const Smt2Sexpr& e, const std::set<std::string>& shadowed, std::set<std::string>& out, int depth) const {
        if (depth > 1536) return;
        if (e.is_atom) {
            if (shadowed.find(e.atom) == shadowed.end() && symbol_bits_.find(e.atom) != symbol_bits_.end()) {
                out.insert(e.atom);
            }
            return;
        }
        if (e.list.size() == 3 && e.list[0].is_atom && e.list[0].atom == "let" && !e.list[1].is_atom) {
            std::set<std::string> next_sh = shadowed;
            for (const auto& b : e.list[1].list) {
                if (!b.is_atom && b.list.size() == 2 && b.list[0].is_atom) {
                    collect_free_syms(b.list[1], shadowed, out, depth + 1);
                    next_sh.insert(b.list[0].atom);
                }
            }
            collect_free_syms(e.list[2], next_sh, out, depth + 1);
            return;
        }
        for (const auto& ch : e.list) collect_free_syms(ch, shadowed, out, depth + 1);
    }

    bool extract_acyclic_sym_def(const Smt2Sexpr& root_e, std::string& out_sym, std::set<std::string>& out_deps) const {
        out_deps.clear();
        std::set<std::string> shadowed;
        const Smt2Sexpr* cur = &root_e;
        int depth = 0;
        while (!cur->is_atom && cur->list.size() == 3 &&
               cur->list[0].is_atom && cur->list[0].atom == "let" && !cur->list[1].is_atom) {
            if (++depth > 1536) return false;
            std::set<std::string> next_sh = shadowed;
            for (const auto& b : cur->list[1].list) {
                if (b.is_atom || b.list.size() != 2 || !b.list[0].is_atom) return false;
                collect_free_syms(b.list[1], shadowed, out_deps, depth + 1);
                next_sh.insert(b.list[0].atom);
            }
            shadowed = std::move(next_sh);
            cur = &cur->list[2];
        }
        if (cur->is_atom || cur->list.size() != 3 || !cur->list[0].is_atom || cur->list[0].atom != "=") return false;
        if (!cur->list[1].is_atom) return false;
        const std::string& s = cur->list[1].atom;
        if (shadowed.find(s) != shadowed.end() || symbol_bits_.find(s) == symbol_bits_.end()) return false;
        collect_free_syms(cur->list[2], shadowed, out_deps, depth + 1);
        if (out_deps.find(s) != out_deps.end()) return false;
        out_sym = s;
        return true;
    }

    bool eval_def_rhs(const Smt2Sexpr& root_e, const Env& base_env, Val& out_rhs) {
        Env local_env;
        const Env* env_ptr = &base_env;
        const Smt2Sexpr* cur = &root_e;
        int depth = 0;
        while (!cur->is_atom && cur->list.size() == 3 &&
               cur->list[0].is_atom && cur->list[0].atom == "let" && !cur->list[1].is_atom) {
            if (++depth > 1536) return false;
            std::vector<std::pair<std::string, Val>> staged;
            staged.reserve(cur->list[1].list.size());
            for (const auto& bind : cur->list[1].list) {
                if (bind.is_atom || bind.list.size() != 2 || !bind.list[0].is_atom) return false;
                Val bv{};
                if (!eval_expr(bind.list[1], *env_ptr, bv, depth + 1)) return false;
                staged.emplace_back(bind.list[0].atom, std::move(bv));
            }
            if (env_ptr != &local_env) {
                local_env = base_env;
                env_ptr = &local_env;
            }
            for (auto& kv : staged) local_env[kv.first] = std::move(kv.second);
            cur = &cur->list[2];
        }
        if (cur->is_atom || cur->list.size() != 3) return false;
        return eval_expr(cur->list[2], *env_ptr, out_rhs, depth + 1);
    }

    bool eval_expr(const Smt2Sexpr& root_e, const Env& base_env, Val& out_val, int depth) {
        if (aborted_ || depth > 1536) return false;

        Env local_env;
        const Env* env_ptr = &base_env;
        const Smt2Sexpr* cur = &root_e;
        while (!cur->is_atom && cur->list.size() == 3 &&
               cur->list[0].is_atom && cur->list[0].atom == "let" && !cur->list[1].is_atom) {
            std::vector<std::pair<std::string, Val>> staged;
            staged.reserve(cur->list[1].list.size());
            for (const auto& bind : cur->list[1].list) {
                if (bind.is_atom || bind.list.size() != 2 || !bind.list[0].is_atom) return false;
                Val bv{};
                if (!eval_expr(bind.list[1], *env_ptr, bv, depth + 1)) return false;
                staged.emplace_back(bind.list[0].atom, std::move(bv));
            }
            if (env_ptr != &local_env) {
                local_env = base_env;
                env_ptr = &local_env;
            }
            for (auto& kv : staged) local_env[kv.first] = std::move(kv.second);
            cur = &cur->list[2];
        }

        const Env& env = *env_ptr;
        const Smt2Sexpr& e = *cur;

        if (e.is_atom) {
            const std::string& a = e.atom;
            if (a == "true") { out_val = {true, false, 0, 0, -1, {kTrueLit}}; return true; }
            if (a == "false") { out_val = {true, false, 0, 0, -1, {kFalseLit}}; return true; }
            if (a.size() > 2 && a[0] == '#' && a[1] == 'b') {
                const size_t w = a.size() - 2;
                if (w == 0 || w > kMaxBitWidth) return false;
                out_val = Val{};
                out_val.bits.resize(w);
                for (size_t i = 0; i < w; ++i) {
                    const char bc = a[a.size() - 1 - i];
                    if (bc != '0' && bc != '1') return false;
                    out_val.bits[i] = (bc == '1') ? kTrueLit : kFalseLit;
                }
                return true;
            }
            if (a.size() > 2 && a[0] == '#' && a[1] == 'x') {
                const size_t ndig = a.size() - 2;
                const size_t w = ndig * 4u;
                if (w == 0 || w > kMaxBitWidth) return false;
                out_val = Val{};
                out_val.bits.resize(w);
                for (size_t d = 0; d < ndig; ++d) {
                    const char hc = a[a.size() - 1 - d];
                    int nib = -1;
                    if (hc >= '0' && hc <= '9') nib = hc - '0';
                    else if (hc >= 'a' && hc <= 'f') nib = 10 + (hc - 'a');
                    else if (hc >= 'A' && hc <= 'F') nib = 10 + (hc - 'A');
                    if (nib < 0) return false;
                    for (size_t b = 0; b < 4u; ++b) {
                        out_val.bits[d * 4u + b] = ((nib >> b) & 1) ? kTrueLit : kFalseLit;
                    }
                }
                return true;
            }
            const auto it = env.find(a);
            if (it != env.end()) { out_val = it->second; return true; }
            const auto mit = macros_.find(a);
            if (mit != macros_.end() && mit->second.param_names.empty()) {
                Env empty_fn_env;
                return eval_expr(mit->second.body, empty_fn_env, out_val, depth + 1);
            }
            return false;
        }

        if (e.list.empty()) return false;

        if (e.list.size() == 3 && e.list[0].is_atom && e.list[0].atom == "_" &&
            e.list[1].is_atom && e.list[1].atom.rfind("bv", 0) == 0 && e.list[2].is_atom) {
            size_t w = 0;
            if (!parse_uint_size(e.list[2].atom, w)) return false;
            out_val = Val{};
            return parse_decimal_bv_const(e.list[1].atom.substr(2), w, out_val.bits);
        }

        if (!e.list[0].is_atom && e.list.size() == 2) {
            const auto& idx = e.list[0].list;
            if (idx.size() == 3 && idx[0].is_atom && idx[0].atom == "as" &&
                idx[1].is_atom && idx[1].atom == "const") {
                size_t kw = 0, vw = 0;
                if (!parse_array_sort(idx[2], kw, vw)) return false;
                Val def_v{};
                if (!eval_expr(e.list[1], env, def_v, depth + 1) || def_v.is_bool || def_v.is_array || def_v.bits.size() != vw) return false;
                ArrayExprNode nd{};
                nd.kind = ArrayNodeKind::CONST_BASE;
                nd.idx_width = kw;
                nd.val_width = vw;
                nd.val_bits = std::move(def_v.bits);
                out_val = Val{false, true, kw, vw, push_array_node(std::move(nd)), {}};
                return !aborted_;
            }
            if (idx.size() >= 3 && idx[0].is_atom && idx[0].atom == "_" && idx[1].is_atom) {
                Val arg{};
                if (!eval_expr(e.list[1], env, arg, depth + 1) || arg.is_bool || arg.is_array) return false;
                const std::string& iop = idx[1].atom;
                if (iop == "extract" && idx.size() == 4 && idx[2].is_atom && idx[3].is_atom) {
                    size_t hi = 0, lo = 0;
                    if (!parse_uint_size(idx[2].atom, hi) || !parse_uint_size(idx[3].atom, lo) || lo > hi || hi >= arg.bits.size()) return false;
                    out_val = {false, false, 0, 0, -1,
                               std::vector<int32_t>(arg.bits.begin() + static_cast<ptrdiff_t>(lo),
                                                    arg.bits.begin() + static_cast<ptrdiff_t>(hi + 1))};
                    return true;
                }
                if ((iop == "zero_extend" || iop == "sign_extend") && idx.size() == 3 && idx[2].is_atom) {
                    size_t k = 0;
                    if (!parse_uint_size(idx[2].atom, k) || arg.bits.size() + k > kMaxBitWidth) return false;
                    out_val = arg;
                    out_val.bits.insert(out_val.bits.end(), k, (iop == "sign_extend") ? arg.bits.back() : kFalseLit);
                    return true;
                }
                if (iop == "repeat" && idx.size() == 3 && idx[2].is_atom) {
                    size_t k = 0;
                    if (!parse_uint_size(idx[2].atom, k) || k == 0 || arg.bits.size() * k > kMaxBitWidth) return false;
                    out_val = Val{};
                    for (size_t r = 0; r < k; ++r) out_val.bits.insert(out_val.bits.end(), arg.bits.begin(), arg.bits.end());
                    return true;
                }
                if ((iop == "rotate_left" || iop == "rotate_right") && idx.size() == 3 && idx[2].is_atom) {
                    size_t k = 0;
                    if (!parse_uint_size(idx[2].atom, k)) return false;
                    const size_t w = arg.bits.size();
                    k %= w;
                    out_val = Val{};
                    out_val.bits.resize(w);
                    for (size_t i = 0; i < w; ++i) {
                        const size_t src = (iop == "rotate_left") ? ((i + w - k) % w) : ((i + k) % w);
                        out_val.bits[i] = arg.bits[src];
                    }
                    return true;
                }
            }
            return false;
        }

        if (!e.list[0].is_atom) return false;
        const std::string& fn = e.list[0].atom;

        std::vector<Val> args(e.list.size() - 1);
        for (size_t i = 1; i < e.list.size(); ++i) {
            if (!eval_expr(e.list[i], env, args[i - 1], depth + 1)) return false;
        }

        if ((fn == "bvsmul_noovfl" || fn == "bvsmul_noudfl" || fn == "bvumul_noovfl") && args.size() == 2) {
            if (try_eval_const_mul_ovfl(fn, args[0], args[1], out_val)) return !aborted_;
        }

        const auto mit = macros_.find(fn);
        if (mit != macros_.end()) {
            if (args.size() != mit->second.param_names.size()) return false;
            Env fn_env;
            for (size_t i = 0; i < args.size(); ++i) fn_env[mit->second.param_names[i]] = args[i];
            return eval_expr(mit->second.body, fn_env, out_val, depth + 1);
        }

        if (fn == "store" && args.size() == 3 && args[0].is_array &&
            !args[1].is_bool && !args[1].is_array && !args[2].is_bool && !args[2].is_array) {
            if (args[1].bits.size() != args[0].arr_idx_width || args[2].bits.size() != args[0].arr_val_width) return false;
            ArrayExprNode nd{};
            nd.kind = ArrayNodeKind::STORE_NODE;
            nd.left_arr = args[0].arr_node_id;
            nd.idx_width = args[0].arr_idx_width;
            nd.val_width = args[0].arr_val_width;
            nd.idx_bits = std::move(args[1].bits);
            nd.val_bits = std::move(args[2].bits);
            out_val = Val{false, true, nd.idx_width, nd.val_width, push_array_node(std::move(nd)), {}};
            return !aborted_;
        }
        if (fn == "select" && args.size() == 2 && args[0].is_array && !args[1].is_bool && !args[1].is_array) {
            if (args[1].bits.size() != args[0].arr_idx_width) return false;
            out_val = {false, false, 0, 0, -1, eval_array_select(args[0].arr_node_id, args[1].bits, 0)};
            return !aborted_ && out_val.bits.size() == args[0].arr_val_width;
        }

        if (fn == "not" && args.size() == 1 && args[0].is_bool && !args[0].is_array) {
            out_val = {true, false, 0, 0, -1, {mk_not(args[0].bits[0])}};
            return true;
        }
        if ((fn == "and" || fn == "or" || fn == "xor") && !args.empty()) {
            if (!args[0].is_bool || args[0].is_array) return false;
            int32_t acc = args[0].bits[0];
            for (size_t i = 1; i < args.size(); ++i) {
                if (!args[i].is_bool || args[i].is_array) return false;
                if (fn == "and") acc = mk_and(acc, args[i].bits[0]);
                else if (fn == "or") acc = mk_or(acc, args[i].bits[0]);
                else acc = mk_xor(acc, args[i].bits[0]);
            }
            out_val = {true, false, 0, 0, -1, {acc}};
            return !aborted_;
        }
        if (fn == "=>" && args.size() >= 2) {
            if (!args.back().is_bool || args.back().is_array) return false;
            int32_t acc = args.back().bits[0];
            for (int i = static_cast<int>(args.size()) - 2; i >= 0; --i) {
                if (!args[static_cast<size_t>(i)].is_bool || args[static_cast<size_t>(i)].is_array) return false;
                acc = mk_or(-args[static_cast<size_t>(i)].bits[0], acc);
            }
            out_val = {true, false, 0, 0, -1, {acc}};
            return !aborted_;
        }
        if (fn == "=" && args.size() >= 2) {
            int32_t all_eq = kTrueLit;
            for (size_t i = 0; i + 1 < args.size(); ++i) {
                if (args[i].is_array || args[i + 1].is_array ||
                    args[i].is_bool != args[i + 1].is_bool || args[i].bits.size() != args[i + 1].bits.size()) return false;
                all_eq = mk_and(all_eq, bv_eq(args[i].bits, args[i + 1].bits));
            }
            out_val = {true, false, 0, 0, -1, {all_eq}};
            return !aborted_;
        }
        if (fn == "distinct" && args.size() >= 2) {
            int32_t all_neq = kTrueLit;
            for (size_t i = 0; i < args.size(); ++i) {
                for (size_t j = i + 1; j < args.size(); ++j) {
                    if (args[i].is_array || args[j].is_array ||
                        args[i].is_bool != args[j].is_bool || args[i].bits.size() != args[j].bits.size()) return false;
                    all_neq = mk_and(all_neq, -bv_eq(args[i].bits, args[j].bits));
                }
            }
            out_val = {true, false, 0, 0, -1, {all_neq}};
            return !aborted_;
        }
        if (fn == "ite" && args.size() == 3 && args[0].is_bool && !args[0].is_array) {
            if (args[1].is_array || args[2].is_array) {
                if (!args[1].is_array || !args[2].is_array ||
                    args[1].arr_idx_width != args[2].arr_idx_width ||
                    args[1].arr_val_width != args[2].arr_val_width) return false;
                if (args[0].bits[0] == kTrueLit || args[1].arr_node_id == args[2].arr_node_id) { out_val = args[1]; return true; }
                if (args[0].bits[0] == kFalseLit) { out_val = args[2]; return true; }
                ArrayExprNode nd{};
                nd.kind = ArrayNodeKind::ITE_NODE;
                nd.left_arr = args[1].arr_node_id;
                nd.right_arr = args[2].arr_node_id;
                nd.cond_lit = args[0].bits[0];
                nd.idx_width = args[1].arr_idx_width;
                nd.val_width = args[1].arr_val_width;
                out_val = Val{false, true, nd.idx_width, nd.val_width, push_array_node(std::move(nd)), {}};
                return !aborted_;
            }
            if (args[1].is_bool != args[2].is_bool || args[1].bits.size() != args[2].bits.size()) return false;
            out_val = {args[1].is_bool, false, 0, 0, -1, mk_ite_bv(args[0].bits[0], args[1].bits, args[2].bits)};
            return !aborted_;
        }
        if ((fn == "bvnot" || fn == "bvneg") && args.size() == 1 && !args[0].is_bool && !args[0].is_array) {
            out_val = {false, false, 0, 0, -1, (fn == "bvnot") ? bv_not(args[0].bits) : bv_neg(args[0].bits)};
            return !aborted_;
        }
        if ((fn == "bvand" || fn == "bvor" || fn == "bvxor" || fn == "bvadd" || fn == "bvmul") && args.size() >= 2) {
            if (args[0].is_bool || args[0].is_array) return false;
            std::vector<int32_t> acc = args[0].bits;
            for (size_t i = 1; i < args.size(); ++i) {
                if (args[i].is_bool || args[i].is_array || args[i].bits.size() != acc.size()) return false;
                if (fn == "bvadd") acc = bv_add_carry(acc, args[i].bits, kFalseLit).first;
                else if (fn == "bvmul") acc = bv_mul(acc, args[i].bits);
                else {
                    for (size_t b = 0; b < acc.size(); ++b) {
                        if (fn == "bvand") acc[b] = mk_and(acc[b], args[i].bits[b]);
                        else if (fn == "bvor") acc[b] = mk_or(acc[b], args[i].bits[b]);
                        else acc[b] = mk_xor(acc[b], args[i].bits[b]);
                    }
                }
            }
            out_val = {false, false, 0, 0, -1, std::move(acc)};
            return !aborted_;
        }
        if (fn == "concat" && args.size() >= 2) {
            std::vector<int32_t> acc;
            for (int i = static_cast<int>(args.size()) - 1; i >= 0; --i) {
                const auto& v = args[static_cast<size_t>(i)];
                if (v.is_bool || v.is_array || acc.size() + v.bits.size() > kMaxBitWidth) return false;
                acc.insert(acc.end(), v.bits.begin(), v.bits.end());
            }
            out_val = {false, false, 0, 0, -1, std::move(acc)};
            return true;
        }
        if (args.size() == 2 && !args[0].is_bool && !args[0].is_array && !args[1].is_bool && !args[1].is_array &&
            args[0].bits.size() == args[1].bits.size()) {
            const auto& a = args[0].bits;
            const auto& b = args[1].bits;
            const size_t w = a.size();
            if (fn == "bvsub") { out_val = {false, false, 0, 0, -1, bv_sub(a, b)}; return !aborted_; }
            if (fn == "bvshl") { out_val = {false, false, 0, 0, -1, bv_shift(a, b, 0)}; return !aborted_; }
            if (fn == "bvlshr") { out_val = {false, false, 0, 0, -1, bv_shift(a, b, 1)}; return !aborted_; }
            if (fn == "bvashr") { out_val = {false, false, 0, 0, -1, bv_shift(a, b, 2)}; return !aborted_; }
            if (fn == "bvnand" || fn == "bvnor" || fn == "bvxnor") {
                std::vector<int32_t> r(w);
                for (size_t i = 0; i < w; ++i) {
                    if (fn == "bvnand") r[i] = -mk_and(a[i], b[i]);
                    else if (fn == "bvnor") r[i] = -mk_or(a[i], b[i]);
                    else r[i] = mk_iff(a[i], b[i]);
                }
                out_val = {false, false, 0, 0, -1, std::move(r)};
                return !aborted_;
            }
            if (fn == "bvcomp") {
                out_val = {false, false, 0, 0, -1, {bv_eq(a, b)}};
                return !aborted_;
            }
            if (fn == "bvudiv" || fn == "bvurem" || fn == "bvudiv_i" || fn == "bvurem_i") {
                const bool is_i = (fn.size() > 2 && fn.substr(fn.size() - 2) == "_i");
                const bool want_q = (fn.rfind("bvudiv", 0) == 0);
                const auto [q, r] = bv_udivrem(a, b);
                std::vector<int32_t> res_bits = want_q ? q : r;
                if (is_i) {
                    int32_t b_zero = kTrueLit;
                    for (int32_t bit : b) b_zero = mk_and(b_zero, -bit);
                    if (b_zero != kFalseLit) {
                        const auto ukey = std::make_pair(fn, a);
                        auto uit = div0_uf_memo_.find(ukey);
                        if (uit == div0_uf_memo_.end()) {
                            std::vector<int32_t> fb(w);
                            for (size_t i = 0; i < w; ++i) fb[i] = new_input_var();
                            uit = div0_uf_memo_.emplace(ukey, std::move(fb)).first;
                        }
                        res_bits = mk_ite_bv(b_zero, uit->second, res_bits);
                    }
                }
                out_val = {false, false, 0, 0, -1, std::move(res_bits)};
                return !aborted_;
            }
            if (fn == "bvsdiv" || fn == "bvsrem" || fn == "bvsmod" ||
                fn == "bvsdiv_i" || fn == "bvsrem_i" || fn == "bvsmod_i") {
                const bool is_i = (fn.size() > 2 && fn.substr(fn.size() - 2) == "_i");
                const std::string base_fn = is_i ? fn.substr(0, fn.size() - 2) : fn;
                const int32_t msb_a = a.back(), msb_b = b.back();
                const auto abs_a = mk_ite_bv(msb_a, bv_neg(a), a);
                const auto abs_b = mk_ite_bv(msb_b, bv_neg(b), b);
                const auto [uq, ur] = bv_udivrem(abs_a, abs_b);
                std::vector<int32_t> res_bits;
                if (base_fn == "bvsdiv") res_bits = mk_ite_bv(mk_xor(msb_a, msb_b), bv_neg(uq), uq);
                else if (base_fn == "bvsrem") res_bits = mk_ite_bv(msb_a, bv_neg(ur), ur);
                else {
                    int32_t u_zero = kTrueLit;
                    for (int32_t bit : ur) u_zero = mk_and(u_zero, -bit);
                    const auto neg_ur = bv_neg(ur);
                    const auto c_10 = bv_add_carry(neg_ur, b, kFalseLit).first;
                    const auto c_01 = bv_add_carry(ur, b, kFalseLit).first;
                    const auto signed_mod = mk_ite_bv(msb_a, mk_ite_bv(msb_b, neg_ur, c_10), mk_ite_bv(msb_b, c_01, ur));
                    res_bits = mk_ite_bv(u_zero, ur, signed_mod);
                }
                if (is_i) {
                    int32_t b_zero = kTrueLit;
                    for (int32_t bit : b) b_zero = mk_and(b_zero, -bit);
                    if (b_zero != kFalseLit) {
                        const auto ukey = std::make_pair(fn, a);
                        auto uit = div0_uf_memo_.find(ukey);
                        if (uit == div0_uf_memo_.end()) {
                            std::vector<int32_t> fb(w);
                            for (size_t i = 0; i < w; ++i) fb[i] = new_input_var();
                            uit = div0_uf_memo_.emplace(ukey, std::move(fb)).first;
                        }
                        res_bits = mk_ite_bv(b_zero, uit->second, res_bits);
                    }
                }
                out_val = {false, false, 0, 0, -1, std::move(res_bits)};
                return !aborted_;
            }
            if (fn == "bvult") { out_val = {true, false, 0, 0, -1, {bv_ult(a, b)}}; return !aborted_; }
            if (fn == "bvugt") { out_val = {true, false, 0, 0, -1, {bv_ult(b, a)}}; return !aborted_; }
            if (fn == "bvule") { out_val = {true, false, 0, 0, -1, {-bv_ult(b, a)}}; return !aborted_; }
            if (fn == "bvuge") { out_val = {true, false, 0, 0, -1, {-bv_ult(a, b)}}; return !aborted_; }
            if (fn == "bvslt") { out_val = {true, false, 0, 0, -1, {bv_slt(a, b)}}; return !aborted_; }
            if (fn == "bvsgt") { out_val = {true, false, 0, 0, -1, {bv_slt(b, a)}}; return !aborted_; }
            if (fn == "bvsle") { out_val = {true, false, 0, 0, -1, {-bv_slt(b, a)}}; return !aborted_; }
            if (fn == "bvsge") { out_val = {true, false, 0, 0, -1, {-bv_slt(a, b)}}; return !aborted_; }
        }
        return false;
    }
};

// ==============================================================================
// 4. INDEPENDENT SAT WITNESS RECONSTRUCTION & SOURCE REPRODUCER EMITTER (ITEM #3)
// ==============================================================================
class AegisCertCounterexampleTestEmitter {
public:
    static int64_t decode_signed_bv_witness(
        const std::vector<int32_t>& sym_bits,
        const std::unordered_map<int32_t, bool>& witness_assignment
    ) {
        uint64_t raw = 0;
        const size_t w = std::min<size_t>(64u, sym_bits.size());
        for (size_t i = 0; i < w; ++i) {
            const int32_t lit = sym_bits[i];
            bool bit_true = false;
            const auto it = witness_assignment.find(std::abs(lit));
            if (it != witness_assignment.end()) {
                bit_true = (lit > 0) ? it->second : !it->second;
            }
            if (bit_true) raw |= (uint64_t{1} << i);
        }
        if (w < 64u && w > 0u && ((raw >> (w - 1u)) & 1u)) {
            raw |= (~uint64_t{0} << w);
        }
        return static_cast<int64_t>(raw);
    }

    static std::string emit_aegis_source_reproducer(
        const std::string& fn_name,
        const std::vector<std::pair<std::string, int64_t>>& ordered_param_values,
        const std::string& violated_obligation_desc
    ) {
        std::ostringstream oss;
        oss << "// Auto-synthesized AegisCert counterexample reproducer (" << violated_obligation_desc << ")\n"
            << "// Witness verified directly against BoolAstNode DAG before emission.\n"
            << "@verify(" << fn_name << "(";
        for (size_t i = 0; i < ordered_param_values.size(); ++i) {
            if (i > 0) oss << ", ";
            oss << ordered_param_values[i].second;
        }
        oss << ") != 0)\n";
        return oss.str();
    }
};

// ==============================================================================
// 5. PORTABLE OFFLINE .ACERT ENVELOPE, SOVEREIGNSIG ED25519 SEAL, LIFECYCLE &
//    COMPOSITIONAL ASSUME-GUARANTEE CHECKER (ITEMS #4, #5, #6)
// ==============================================================================
struct AcertDependencyLink {
    std::string lemma_claim_id;
    std::string lemma_acert_sha256;
    int64_t guaranteed_lower_bound = 0;
    int64_t guaranteed_upper_bound = 0;
};

struct PortableAcertArtifact {
    std::string format_version = "aegiscert-acert-v1";
    std::string claim_identity;
    std::string formal_proposition;
    std::string source_path;
    std::string source_sha256;
    std::string dep_closure_sha256;
    std::string semantic_version = "aegis_ast_v1+smtlib_2.6";
    std::string proof_calculus = "TSEITIN_LRAT_RUP_V1"; // or FARKAS_CG_BIGNUM_V1, SYNTACTIC_FALSE_V1
    std::string checker_identity = "aegiscert_standalone_rocq911_v1";
    std::string verification_policy = "STANDARD_MATH_REQUIRED_SIG_OPTIONAL";
    std::string rocq_soundness_sha256;
    bool cake_lpr_externally_checked = false;
    bool cake_pb_externally_checked = false;
    bool cake_vipr_externally_checked = false;
    bool rocq_ref_checked = false;
    int64_t axis_q_verdict = 1;
    std::string assumptions_summary;
    std::string coverage_limitations;

    // Embedded self-contained mathematical evidence
    int32_t bool_root_lit = 0;
    std::vector<BoolAstNode> bool_dag;
    std::string dimacs_cnf_text;
    std::string ascii_lrat_text;

    std::vector<LinearInequalityRow> farkas_rows;
    std::vector<FarkasCgStep> farkas_steps;
    std::string syntactic_smt2_text;

    uint8_t poly_mod_bits = 64;
    uint64_t poly_prime_mod = 0ULL;
    uint32_t poly_lhs_idx = 0;
    uint32_t poly_rhs_idx = 0;
    std::vector<PolyRingNode> poly_nodes;

    std::string metamath_db_text;
    std::string metamath_target_label;

    // Compositional assume-guarantee contract bounds & dependencies
    int64_t required_dep_lower_bound = 0;
    int64_t required_dep_upper_bound = 0;
    bool has_compositional_dep_bound = false;
    int64_t established_lower_bound = 0;
    int64_t established_upper_bound = 0;
    std::vector<AcertDependencyLink> dependencies;

    // Optional SovereignSig Ed25519 offline cryptographic seal
    std::string canonical_body_sha256;
    std::string signer_pubkey_hex;
    std::string ed25519_signature_hex;
};

class AegisCertPolyRingSmt2Extractor {
public:
    struct ExtractedPolyObligation {
        uint8_t mod_bits = 64;
        std::vector<PolyRingNode> nodes;
        std::vector<std::pair<uint32_t, uint32_t>> eq_pairs;
    };

    static std::string serialize_rocq_ref_poly_file(
        const std::vector<PolyRingNode>& nodes,
        uint32_t lhs_idx,
        uint32_t rhs_idx,
        uint8_t mod_bits
    ) {
        std::ostringstream oss;
        oss << "MOD_BITS=" << static_cast<unsigned>(mod_bits) << "\n"
            << "LHS=" << lhs_idx << "\n"
            << "RHS=" << rhs_idx << "\n";
        for (const auto& nd : nodes) {
            oss << "NODE=" << static_cast<unsigned>(nd.op) << "," << nd.lhs << "," << nd.rhs << ",";
            if (mod_bits == 0) oss << static_cast<int64_t>(nd.imm_u64);
            else oss << nd.imm_u64;
            oss << "\n";
        }
        return oss.str();
    }

    static bool extract_unsat_ring_obligation_from_smt2(const std::string& raw_smt2, ExtractedPolyObligation& out) {
        out = ExtractedPolyObligation{};
        std::vector<Smt2Sexpr> forest;
        if (!AegisA3Smt2DialectNormalizer::parse_sexpr_forest(raw_smt2, forest)) return false;

        struct BoolForm {
            int kind = 0; // 1 = POS_EQ_CONJ (empty pairs == tautological true), 2 = NEG_EQ_CONJ
            std::vector<std::pair<uint32_t, uint32_t>> pairs;
        };

        uint8_t detected_width = 0;
        std::unordered_map<std::string, uint32_t> global_bv_vars;
        std::unordered_set<std::string> global_bool_vars;
        std::unordered_map<std::string, BoolForm> global_ble;
        std::unordered_map<std::string, BoolForm> global_ind_bv; // BV sym == ite(POS_EQ_CONJ, 1, 0)
        std::unordered_map<std::string, std::vector<std::pair<uint32_t, uint32_t>>> negated_po_defs;
        std::vector<std::pair<uint32_t, uint32_t>> proven_contradiction_pairs;
        bool saw_contradiction = false;
        bool saw_check_sat = false;

        auto push_node = [&](PolyOp op, uint32_t l, uint32_t r, uint64_t imm) -> uint32_t {
            const uint32_t idx = static_cast<uint32_t>(out.nodes.size());
            out.nodes.push_back(PolyRingNode{op, l, r, imm});
            return idx;
        };

        auto parse_u64_dec = [](const std::string& s, uint64_t& v_out) -> bool {
            if (s.empty()) return false;
            uint64_t v = 0;
            for (char c : s) {
                if (c < '0' || c > '9') return false;
                const uint64_t d = static_cast<uint64_t>(c - '0');
                if (v > (~uint64_t{0} - d) / 10ULL) return false;
                v = v * 10ULL + d;
            }
            v_out = v;
            return true;
        };

        auto is_bv_const_u64 = [&](const Smt2Sexpr& n, uint64_t expected) -> bool {
            if (n.is_atom) {
                if (n.atom.size() == 18 && n.atom[0] == '#' && n.atom[1] == 'x') {
                    uint64_t v = 0;
                    for (size_t i = 2; i < 18; ++i) {
                        const char c = n.atom[i];
                        uint64_t nib = (c >= '0' && c <= '9') ? (c - '0')
                            : ((c >= 'a' && c <= 'f') ? (10 + c - 'a') : ((c >= 'A' && c <= 'F') ? (10 + c - 'A') : 99));
                        if (nib > 15) return false;
                        v = (v << 4u) | nib;
                    }
                    return v == expected;
                }
                return false;
            }
            if (n.list.size() == 3 && n.list[0].is_atom && n.list[0].atom == "_" &&
                n.list[1].is_atom && n.list[1].atom.rfind("bv", 0) == 0 && n.list[2].is_atom) {
                uint64_t w64 = 0, val = 0;
                return parse_u64_dec(n.list[2].atom, w64) && w64 == 64 &&
                       parse_u64_dec(n.list[1].atom.substr(2), val) && val == expected;
            }
            return false;
        };

        std::function<bool(const Smt2Sexpr&,
                           const std::unordered_map<std::string, uint32_t>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           uint32_t&, int)> compile_bv;

        std::function<bool(const Smt2Sexpr&,
                           const std::unordered_map<std::string, uint32_t>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           BoolForm&, int)> compile_ind_bv;

        std::function<bool(const Smt2Sexpr&,
                           const std::unordered_map<std::string, uint32_t>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           const std::unordered_map<std::string, BoolForm>&,
                           BoolForm&, int)> compile_bool;

        compile_bv = [&](const Smt2Sexpr& e,
                         const std::unordered_map<std::string, uint32_t>& bve,
                         const std::unordered_map<std::string, BoolForm>& ble,
                         const std::unordered_map<std::string, BoolForm>& ind,
                         uint32_t& idx_out, int depth) -> bool {
            if (depth > 512 || out.nodes.size() > 32768u) return false;
            if (e.is_atom) {
                const std::string& a = e.atom;
                const auto it = bve.find(a);
                if (it != bve.end()) { idx_out = it->second; return true; }
                if (a.size() > 2 && a[0] == '#' && a[1] == 'x') {
                    const size_t w = (a.size() - 2) * 4u;
                    if (w == 0 || w > 64 || (detected_width != 0 && detected_width != w)) return false;
                    detected_width = static_cast<uint8_t>(w);
                    uint64_t v = 0;
                    for (size_t i = 2; i < a.size(); ++i) {
                        const char c = a[i];
                        uint64_t nib = 0;
                        if (c >= '0' && c <= '9') nib = static_cast<uint64_t>(c - '0');
                        else if (c >= 'a' && c <= 'f') nib = static_cast<uint64_t>(10 + c - 'a');
                        else if (c >= 'A' && c <= 'F') nib = static_cast<uint64_t>(10 + c - 'A');
                        else return false;
                        v = (v << 4u) | nib;
                    }
                    idx_out = push_node(PolyOp::CONST, 0, 0, v);
                    return true;
                }
                return false;
            }
            if (e.list.empty()) return false;
            if (e.list.size() == 3 && e.list[0].is_atom && e.list[0].atom == "_" &&
                e.list[1].is_atom && e.list[1].atom.rfind("bv", 0) == 0 && e.list[2].is_atom) {
                uint64_t w64 = 0, val = 0;
                if (!parse_u64_dec(e.list[2].atom, w64) || w64 == 0 || w64 > 64) return false;
                if (detected_width != 0 && detected_width != w64) return false;
                detected_width = static_cast<uint8_t>(w64);
                if (!parse_u64_dec(e.list[1].atom.substr(2), val)) return false;
                idx_out = push_node(PolyOp::CONST, 0, 0, val);
                return true;
            }
            if (!e.list[0].is_atom) return false;
            const std::string& hd = e.list[0].atom;
            if (hd == "let" && e.list.size() == 3 && !e.list[1].is_atom) {
                auto nbv = bve;
                auto nbl = ble;
                auto nind = ind;
                for (const auto& b : e.list[1].list) {
                    if (b.is_atom || b.list.size() != 2 || !b.list[0].is_atom) return false;
                    uint32_t sub_idx = 0;
                    BoolForm sub_bf{};
                    if (compile_ind_bv(b.list[1], bve, ble, ind, sub_bf, depth + 1)) nind[b.list[0].atom] = std::move(sub_bf);
                    else if (compile_bv(b.list[1], bve, ble, ind, sub_idx, depth + 1)) nbv[b.list[0].atom] = sub_idx;
                    else if (compile_bool(b.list[1], bve, ble, ind, sub_bf, depth + 1)) nbl[b.list[0].atom] = std::move(sub_bf);
                    else return false;
                }
                return compile_bv(e.list[2], nbv, nbl, nind, idx_out, depth + 1);
            }
            if (hd == "bvneg" && e.list.size() == 2) {
                uint32_t a = 0;
                if (!compile_bv(e.list[1], bve, ble, ind, a, depth + 1)) return false;
                idx_out = push_node(PolyOp::NEG, a, 0, 0);
                return true;
            }
            if (hd == "bvsub" && e.list.size() == 3) {
                uint32_t a = 0, b = 0;
                if (!compile_bv(e.list[1], bve, ble, ind, a, depth + 1) || !compile_bv(e.list[2], bve, ble, ind, b, depth + 1)) return false;
                idx_out = push_node(PolyOp::SUB, a, b, 0);
                return true;
            }
            if ((hd == "bvadd" || hd == "bvmul") && e.list.size() >= 3) {
                uint32_t acc = 0;
                if (!compile_bv(e.list[1], bve, ble, ind, acc, depth + 1)) return false;
                for (size_t i = 2; i < e.list.size(); ++i) {
                    uint32_t rhs = 0;
                    if (!compile_bv(e.list[i], bve, ble, ind, rhs, depth + 1)) return false;
                    acc = push_node((hd == "bvadd") ? PolyOp::ADD : PolyOp::MUL, acc, rhs, 0);
                }
                idx_out = acc;
                return true;
            }
            return false;
        };

        // Recognizes exact 0/1 indicator bit-vector expressions ite(C, 1, 0) where C is POS_EQ_CONJ (kind == 1)
        compile_ind_bv = [&](const Smt2Sexpr& e,
                             const std::unordered_map<std::string, uint32_t>& bve,
                             const std::unordered_map<std::string, BoolForm>& ble,
                             const std::unordered_map<std::string, BoolForm>& ind,
                             BoolForm& ind_out, int depth) -> bool {
            if (depth > 512) return false;
            if (e.is_atom) {
                if (is_bv_const_u64(e, 1ULL)) { ind_out = BoolForm{1, {}}; return true; }
                const auto it = ind.find(e.atom);
                if (it != ind.end()) { ind_out = it->second; return true; }
                return false;
            }
            if (e.list.empty()) return false;
            if (is_bv_const_u64(e, 1ULL)) { ind_out = BoolForm{1, {}}; return true; }
            if (!e.list[0].is_atom) return false;
            const std::string& hd = e.list[0].atom;
            if (hd == "let" && e.list.size() == 3 && !e.list[1].is_atom) {
                auto nbv = bve;
                auto nbl = ble;
                auto nind = ind;
                for (const auto& b : e.list[1].list) {
                    if (b.is_atom || b.list.size() != 2 || !b.list[0].is_atom) return false;
                    uint32_t si = 0;
                    BoolForm sbf{};
                    if (compile_ind_bv(b.list[1], bve, ble, ind, sbf, depth + 1)) nind[b.list[0].atom] = std::move(sbf);
                    else if (compile_bv(b.list[1], bve, ble, ind, si, depth + 1)) nbv[b.list[0].atom] = si;
                    else if (compile_bool(b.list[1], bve, ble, ind, sbf, depth + 1)) nbl[b.list[0].atom] = std::move(sbf);
                    else return false;
                }
                return compile_ind_bv(e.list[2], nbv, nbl, nind, ind_out, depth + 1);
            }
            if (hd == "ite" && e.list.size() == 4) {
                if (e.list[1].is_atom && e.list[1].atom == "true") return compile_ind_bv(e.list[2], bve, ble, ind, ind_out, depth + 1);
                if (e.list[1].is_atom && e.list[1].atom == "false") return compile_ind_bv(e.list[3], bve, ble, ind, ind_out, depth + 1);
                BoolForm cond{};
                if (!compile_bool(e.list[1], bve, ble, ind, cond, depth + 1)) return false;
                // (ite C <Ind(C2)> 0) -> Ind(C /\ C2)
                auto is_zero_bv_expr = [&](const auto& self, const Smt2Sexpr& zn, int zd) -> bool {
                    if (zd > 64) return false;
                    if (is_bv_const_u64(zn, 0ULL)) return true;
                    if (!zn.is_atom && zn.list.size() == 4 && zn.list[0].is_atom && zn.list[0].atom == "ite") {
                        if (zn.list[1].is_atom && zn.list[1].atom == "true") return self(self, zn.list[2], zd + 1);
                        if (zn.list[1].is_atom && zn.list[1].atom == "false") return self(self, zn.list[3], zd + 1);
                    }
                    return false;
                };
                if (cond.kind == 1 && is_zero_bv_expr(is_zero_bv_expr, e.list[3], 0)) {
                    BoolForm sub{};
                    if (!compile_ind_bv(e.list[2], bve, ble, ind, sub, depth + 1)) return false;
                    cond.pairs.insert(cond.pairs.end(), sub.pairs.begin(), sub.pairs.end());
                    ind_out = std::move(cond);
                    return true;
                }
                // (ite (not C) 0 <Ind(C2)>) -> Ind(C /\ C2)
                if (cond.kind == 2 && is_zero_bv_expr(is_zero_bv_expr, e.list[2], 0)) {
                    BoolForm sub{};
                    if (!compile_ind_bv(e.list[3], bve, ble, ind, sub, depth + 1)) return false;
                    BoolForm conj{1, std::move(cond.pairs)};
                    conj.pairs.insert(conj.pairs.end(), sub.pairs.begin(), sub.pairs.end());
                    ind_out = std::move(conj);
                    return true;
                }
            }
            return false;
        };

        compile_bool = [&](const Smt2Sexpr& e,
                           const std::unordered_map<std::string, uint32_t>& bve,
                           const std::unordered_map<std::string, BoolForm>& ble,
                           const std::unordered_map<std::string, BoolForm>& ind,
                           BoolForm& bf_out, int depth) -> bool {
            if (depth > 512) return false;
            const Smt2Sexpr* cur = &e;
            std::unordered_map<std::string, uint32_t> local_bve;
            std::unordered_map<std::string, BoolForm> local_ble;
            std::unordered_map<std::string, BoolForm> local_ind;
            const auto* bve_p = &bve;
            const auto* ble_p = &ble;
            const auto* ind_p = &ind;
            while (!cur->is_atom && cur->list.size() == 3 &&
                   cur->list[0].is_atom && cur->list[0].atom == "let" && !cur->list[1].is_atom) {
                std::vector<std::pair<std::string, uint32_t>> st_bv;
                std::vector<std::pair<std::string, BoolForm>> st_bl;
                std::vector<std::pair<std::string, BoolForm>> st_ind;
                for (const auto& b : cur->list[1].list) {
                    if (b.is_atom || b.list.size() != 2 || !b.list[0].is_atom) return false;
                    uint32_t si = 0;
                    BoolForm sbf{};
                    if (compile_ind_bv(b.list[1], *bve_p, *ble_p, *ind_p, sbf, depth + 1)) st_ind.emplace_back(b.list[0].atom, std::move(sbf));
                    else if (compile_bv(b.list[1], *bve_p, *ble_p, *ind_p, si, depth + 1)) st_bv.emplace_back(b.list[0].atom, si);
                    else if (compile_bool(b.list[1], *bve_p, *ble_p, *ind_p, sbf, depth + 1)) st_bl.emplace_back(b.list[0].atom, std::move(sbf));
                    else return false;
                }
                if (bve_p != &local_bve) { local_bve = bve; bve_p = &local_bve; }
                if (ble_p != &local_ble) { local_ble = ble; ble_p = &local_ble; }
                if (ind_p != &local_ind) { local_ind = ind; ind_p = &local_ind; }
                for (auto& kv : st_bv) local_bve[kv.first] = kv.second;
                for (auto& kv : st_bl) local_ble[kv.first] = std::move(kv.second);
                for (auto& kv : st_ind) local_ind[kv.first] = std::move(kv.second);
                cur = &cur->list[2];
            }
            if (cur->is_atom) {
                if (cur->atom == "true") { bf_out = BoolForm{1, {}}; return true; }
                const auto it = ble_p->find(cur->atom);
                if (it != ble_p->end()) { bf_out = it->second; return true; }
                return false;
            }
            if (cur->list.empty() || !cur->list[0].is_atom) return false;
            const std::string& hd = cur->list[0].atom;
            if (hd == "ite" && cur->list.size() == 4) {
                if (cur->list[1].is_atom && cur->list[1].atom == "true") {
                    return compile_bool(cur->list[2], *bve_p, *ble_p, *ind_p, bf_out, depth + 1);
                }
                if (cur->list[1].is_atom && cur->list[1].atom == "false") {
                    return compile_bool(cur->list[3], *bve_p, *ble_p, *ind_p, bf_out, depth + 1);
                }
                BoolForm cbf{}, tbf{};
                if (cur->list[3].is_atom && cur->list[3].atom == "false" &&
                    compile_bool(cur->list[1], *bve_p, *ble_p, *ind_p, cbf, depth + 1) && cbf.kind == 1 &&
                    compile_bool(cur->list[2], *bve_p, *ble_p, *ind_p, tbf, depth + 1) && tbf.kind == 1) {
                    cbf.pairs.insert(cbf.pairs.end(), tbf.pairs.begin(), tbf.pairs.end());
                    bf_out = std::move(cbf);
                    return true;
                }
                return false;
            }
            if (hd == "distinct" && cur->list.size() == 3) {
                BoolForm ibf{};
                if ((is_bv_const_u64(cur->list[2], 0ULL) && compile_ind_bv(cur->list[1], *bve_p, *ble_p, *ind_p, ibf, depth + 1)) ||
                    (is_bv_const_u64(cur->list[1], 0ULL) && compile_ind_bv(cur->list[2], *bve_p, *ble_p, *ind_p, ibf, depth + 1))) {
                    bf_out = std::move(ibf);
                    return true;
                }
                return false;
            }
            if (hd == "=" && cur->list.size() == 3) {
                if (cur->list[1].is_atom && global_bool_vars.count(cur->list[1].atom)) {
                    BoolForm sub{};
                    if (compile_bool(cur->list[2], *bve_p, *ble_p, *ind_p, sub, depth + 1)) {
                        if (sub.kind == 2) {
                            negated_po_defs[cur->list[1].atom] = sub.pairs;
                        } else if (sub.kind == 1) {
                            global_ble[cur->list[1].atom] = sub;
                        }
                        bf_out = BoolForm{0, {}};
                        return true;
                    }
                }
                if (cur->list[1].is_atom && global_bv_vars.count(cur->list[1].atom)) {
                    BoolForm ind_sub{};
                    if (compile_ind_bv(cur->list[2], *bve_p, *ble_p, *ind_p, ind_sub, depth + 1)) {
                        global_ind_bv[cur->list[1].atom] = std::move(ind_sub);
                        global_bv_vars.erase(cur->list[1].atom);
                        bf_out = BoolForm{0, {}};
                        return true;
                    }
                }
                BoolForm ibf{};
                if ((is_bv_const_u64(cur->list[2], 1ULL) && compile_ind_bv(cur->list[1], *bve_p, *ble_p, *ind_p, ibf, depth + 1)) ||
                    (is_bv_const_u64(cur->list[1], 1ULL) && compile_ind_bv(cur->list[2], *bve_p, *ble_p, *ind_p, ibf, depth + 1))) {
                    bf_out = std::move(ibf);
                    return true;
                }
                uint32_t l = 0, r = 0;
                if (compile_bv(cur->list[1], *bve_p, *ble_p, *ind_p, l, depth + 1) &&
                    compile_bv(cur->list[2], *bve_p, *ble_p, *ind_p, r, depth + 1)) {
                    bf_out = BoolForm{1, {{l, r}}};
                    return true;
                }
                return false;
            }
            if (hd == "and" && cur->list.size() >= 2) {
                BoolForm acc{1, {}};
                for (size_t i = 1; i < cur->list.size(); ++i) {
                    BoolForm ch{};
                    if (!compile_bool(cur->list[i], *bve_p, *ble_p, *ind_p, ch, depth + 1) || ch.kind != 1) return false;
                    acc.pairs.insert(acc.pairs.end(), ch.pairs.begin(), ch.pairs.end());
                }
                bf_out = std::move(acc);
                return true;
            }
            if (hd == "not" && cur->list.size() == 2) {
                BoolForm ch{};
                if (!compile_bool(cur->list[1], *bve_p, *ble_p, *ind_p, ch, depth + 1) || ch.kind != 1 || ch.pairs.empty()) return false;
                bf_out = BoolForm{2, std::move(ch.pairs)};
                return true;
            }
            return false;
        };

        uint32_t next_var_id = 0;
        for (const auto& cmd_raw : forest) {
            const Smt2Sexpr cmd = AegisA3Smt2DialectNormalizer::normalize_node(cmd_raw, 0);
            if (cmd.is_atom || cmd.list.empty() || !cmd.list[0].is_atom) continue;
            const std::string& op = cmd.list[0].atom;
            if (op == "reset") return false;
            if (op == "check-sat") { saw_check_sat = true; continue; }
            if ((op == "declare-const" && cmd.list.size() == 3 && cmd.list[1].is_atom) ||
                (op == "declare-fun" && cmd.list.size() == 4 && cmd.list[1].is_atom && !cmd.list[2].is_atom && cmd.list[2].list.empty())) {
                const Smt2Sexpr& srt = (op == "declare-const") ? cmd.list[2] : cmd.list[3];
                if (srt.is_atom && srt.atom == "Bool") {
                    global_bool_vars.insert(cmd.list[1].atom);
                } else if (!srt.is_atom && srt.list.size() == 3 && srt.list[0].is_atom && srt.list[0].atom == "_" &&
                           srt.list[1].is_atom && srt.list[1].atom == "BitVec" && srt.list[2].is_atom) {
                    uint64_t w64 = 0;
                    if (!parse_u64_dec(srt.list[2].atom, w64) || w64 == 0 || w64 > 64) return false;
                    if (detected_width != 0 && detected_width != w64) return false;
                    detected_width = static_cast<uint8_t>(w64);
                    global_bv_vars[cmd.list[1].atom] = push_node(PolyOp::VAR, next_var_id++, 0, 0);
                }
                continue;
            }
            if (op == "assert" && cmd.list.size() == 2) {
                const Smt2Sexpr& body = cmd.list[1];
                if (body.is_atom && negated_po_defs.count(body.atom)) {
                    proven_contradiction_pairs = negated_po_defs[body.atom];
                    saw_contradiction = !proven_contradiction_pairs.empty();
                    continue;
                }
                if (!body.is_atom && !body.list.empty() && body.list[0].is_atom && body.list[0].atom == "or") {
                    std::vector<std::pair<uint32_t, uint32_t>> all_or_pairs;
                    bool all_covered = (body.list.size() >= 2);
                    for (size_t i = 1; i < body.list.size(); ++i) {
                        if (!body.list[i].is_atom || !negated_po_defs.count(body.list[i].atom)) { all_covered = false; break; }
                        const auto& ps = negated_po_defs[body.list[i].atom];
                        all_or_pairs.insert(all_or_pairs.end(), ps.begin(), ps.end());
                    }
                    if (all_covered && !all_or_pairs.empty()) {
                        proven_contradiction_pairs = std::move(all_or_pairs);
                        saw_contradiction = true;
                        continue;
                    }
                }
                BoolForm bf{};
                if (compile_bool(body, global_bv_vars, global_ble, global_ind_bv, bf, 0) && bf.kind == 2 && !bf.pairs.empty()) {
                    proven_contradiction_pairs = std::move(bf.pairs);
                    saw_contradiction = true;
                }
            }
        }

        if (!saw_check_sat || !saw_contradiction || detected_width == 0 || proven_contradiction_pairs.empty()) return false;
        for (const auto& [l, r] : proven_contradiction_pairs) {
            if (AegisCertPolyRingVerifier::verify_polynomial_identity(out.nodes, l, r, detected_width) != 1) {
                return false;
            }
        }
        out.mod_bits = detected_width;
        out.eq_pairs = std::move(proven_contradiction_pairs);
        return true;
    }
};

struct AcertOfflineVerificationReport {
    bool signature_present = false;
    bool signature_valid = false;
    std::string signature_status = "NOT_PRESENT"; // VALID | INVALID | NOT_PRESENT
    int64_t translation_verdict = 1;              // 1 = VALID, -9715 = MISMATCH
    int64_t dependency_verdict = 1;               // 1 = VALID, -9733 = MISMATCH
    int64_t mathematical_verdict = -9710;         // 1 = VALID_FOREVER (unless checker revoked: -9732)
    int64_t applicability_verdict = 1;            // 1 = MATCH/APPLICABLE, -9734 = SOURCE_DRIFT
    std::string source_identity_status = "UNCHECKED_OFFLINE"; // MATCH | DRIFT_MISMATCH | UNCHECKED_OFFLINE
    int64_t overall_verdict = -9710;              // Reflects math + applicability + signature policy
    ImplementationCorrespondenceRecord correspondence{};
    std::string detail;
};

// Category 8 Guard: Content-addressed digest cache bound strictly to canonical formula + calculus + checker ID.
class AegisCertVerifiedDigestCache {
    std::unordered_map<std::string, int64_t> entries_;
public:
    static std::string compute_binding_key(
        const std::string& canonical_formula,
        const std::string& calculus,
        const std::string& checker_id
    ) {
        return sha256_hex(canonical_formula + "\nCALC=" + calculus + "\nCHK=" + checker_id);
    }

    void record_verified(
        const std::string& canonical_formula,
        const std::string& calculus,
        const std::string& checker_id,
        int64_t verdict
    ) {
        if (verdict == 1) {
            entries_[compute_binding_key(canonical_formula, calculus, checker_id)] = 1;
        }
    }

    int64_t lookup_verified(
        const std::string& canonical_formula,
        const std::string& calculus,
        const std::string& checker_id,
        const std::unordered_set<std::string>& revoked_checkers = {}
    ) const {
        if (revoked_checkers.find(checker_id) != revoked_checkers.end()) return -9732;
        const auto it = entries_.find(compute_binding_key(canonical_formula, calculus, checker_id));
        return (it != entries_.end()) ? it->second : 0;
    }
};

class AegisCertPortableEnvelope {
public:
    static std::string bytes_to_hex(const unsigned char* buf, size_t len) {
        std::ostringstream oss;
        for (size_t i = 0; i < len; ++i) {
            oss << std::hex << std::setw(2) << std::setfill('0') << static_cast<int>(buf[i]);
        }
        return oss.str();
    }

    static bool hex_to_bytes(const std::string& hex, std::vector<unsigned char>& out) {
        if (hex.size() % 2 != 0) return false;
        out.resize(hex.size() / 2);
        for (size_t i = 0; i < out.size(); ++i) {
            auto nib = [](char c) -> int {
                if (c >= '0' && c <= '9') return c - '0';
                if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
                if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
                return -1;
            };
            const int hi = nib(hex[2 * i]);
            const int lo = nib(hex[2 * i + 1]);
            if (hi < 0 || lo < 0) return false;
            out[i] = static_cast<unsigned char>((hi << 4) | lo);
        }
        return true;
    }

    static std::string hex_encode_str(const std::string& s) {
        return bytes_to_hex(reinterpret_cast<const unsigned char*>(s.data()), s.size());
    }

    static bool hex_decode_str(const std::string& hex, std::string& out) {
        std::vector<unsigned char> b;
        if (!hex_to_bytes(hex, b)) return false;
        out.assign(reinterpret_cast<const char*>(b.data()), b.size());
        return true;
    }

    static bool derive_ed25519_keypair_from_seed(
        const std::array<unsigned char, 32>& seed,
        std::string& out_pub_hex,
        EVP_PKEY** out_pkey
    ) {
        *out_pkey = EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr, seed.data(), seed.size());
        if (!*out_pkey) return false;
        unsigned char pub[32];
        size_t pub_len = sizeof(pub);
        if (EVP_PKEY_get_raw_public_key(*out_pkey, pub, &pub_len) != 1 || pub_len != 32) {
            EVP_PKEY_free(*out_pkey);
            *out_pkey = nullptr;
            return false;
        }
        out_pub_hex = bytes_to_hex(pub, 32);
        return true;
    }

    static std::string serialize_canonical_body(const PortableAcertArtifact& a) {
        std::ostringstream oss;
        oss << "ACERT_FORMAT=" << a.format_version << "\n"
            << "CLAIM_ID=" << hex_encode_str(a.claim_identity) << "\n"
            << "FORMAL_PROP=" << hex_encode_str(a.formal_proposition) << "\n"
            << "SOURCE_PATH=" << hex_encode_str(a.source_path) << "\n"
            << "SOURCE_SHA256=" << a.source_sha256 << "\n"
            << "DEP_CLOSURE_SHA256=" << a.dep_closure_sha256 << "\n"
            << "SEMANTIC_VERSION=" << hex_encode_str(a.semantic_version) << "\n"
            << "PROOF_CALCULUS=" << a.proof_calculus << "\n"
            << "CHECKER_IDENTITY=" << a.checker_identity << "\n"
            << "VERIFICATION_POLICY=" << a.verification_policy << "\n"
            << "ROCQ_SOUNDNESS_SHA256=" << a.rocq_soundness_sha256 << "\n"
            << "CAKE_LPR_CHECKED=" << (a.cake_lpr_externally_checked ? 1 : 0) << "\n";
        if (a.cake_pb_externally_checked) oss << "CAKE_PB_CHECKED=1\n";
        if (a.cake_vipr_externally_checked) oss << "CAKE_VIPR_CHECKED=1\n";
        oss << "ROCQ_REF_CHECKED=" << (a.rocq_ref_checked ? 1 : 0) << "\n"
            << "AXIS_Q_VERDICT=" << a.axis_q_verdict << "\n"
            << "ASSUMPTIONS=" << hex_encode_str(a.assumptions_summary) << "\n"
            << "LIMITATIONS=" << hex_encode_str(a.coverage_limitations) << "\n"
            << "BOOL_ROOT_LIT=" << a.bool_root_lit << "\n"
            << "BOOL_DAG_COUNT=" << a.bool_dag.size() << "\n";
        for (const auto& n : a.bool_dag) {
            oss << "DAG_NODE=" << n.var_id << "," << static_cast<int>(n.op) << "," << n.left_var << "," << n.right_var << "\n";
        }
        oss << "DIMACS_CNF_HEX=" << hex_encode_str(a.dimacs_cnf_text) << "\n"
            << "ASCII_LRAT_HEX=" << hex_encode_str(a.ascii_lrat_text) << "\n"
            << "FARKAS_ROWS=" << a.farkas_rows.size() << "\n";
        for (const auto& r : a.farkas_rows) {
            oss << "FROW=" << r.rhs_dec;
            for (const auto& c : r.coeffs_dec) oss << "," << c;
            oss << "\n";
        }
        oss << "FARKAS_STEPS=" << a.farkas_steps.size() << "\n";
        for (const auto& st : a.farkas_steps) {
            oss << "FSTEP=" << st.cg_divisor_dec;
            for (const auto& [idx, w] : st.row_weights) oss << "," << idx << ":" << w;
            oss << "\n";
        }
        oss << "SYNTACTIC_SMT2_HEX=" << hex_encode_str(a.syntactic_smt2_text) << "\n";
        if (!a.poly_nodes.empty() || a.proof_calculus == "POLY_RING_Z_MOD2W_V1" || a.proof_calculus == "POLY_RING_PRIME_MOD_V1") {
            oss << "POLY_META=" << static_cast<unsigned>(a.poly_mod_bits) << ","
                << a.poly_lhs_idx << "," << a.poly_rhs_idx << "," << a.poly_nodes.size() << "\n";
            if (a.poly_prime_mod != 0ULL || a.proof_calculus == "POLY_RING_PRIME_MOD_V1") {
                oss << "POLY_PRIME_MOD=" << a.poly_prime_mod << "\n";
            }
            for (const auto& pn : a.poly_nodes) {
                oss << "PNODE=" << static_cast<unsigned>(pn.op) << ","
                    << pn.lhs << "," << pn.rhs << "," << pn.imm_u64 << "\n";
            }
        }
        if (!a.metamath_db_text.empty() || a.proof_calculus == "METAMATH_MM_V1") {
            oss << "METAMATH_TARGET_LABEL=" << hex_encode_str(a.metamath_target_label) << "\n"
                << "METAMATH_DB_HEX=" << hex_encode_str(a.metamath_db_text) << "\n";
        }
        oss << "HAS_COMP_DEP_BOUND=" << (a.has_compositional_dep_bound ? 1 : 0) << "\n"
            << "REQ_DEP_BOUNDS=" << a.required_dep_lower_bound << "," << a.required_dep_upper_bound << "\n"
            << "EST_BOUNDS=" << a.established_lower_bound << "," << a.established_upper_bound << "\n"
            << "DEP_COUNT=" << a.dependencies.size() << "\n";
        for (const auto& d : a.dependencies) {
            oss << "DEP_LINK=" << hex_encode_str(d.lemma_claim_id) << "," << d.lemma_acert_sha256
                << "," << d.guaranteed_lower_bound << "," << d.guaranteed_upper_bound << "\n";
        }
        return oss.str();
    }

    static void finalize_unsigned_acert_manifest(PortableAcertArtifact& artifact) {
        artifact.canonical_body_sha256 = sha256_hex(serialize_canonical_body(artifact));
        artifact.signer_pubkey_hex.clear();
        artifact.ed25519_signature_hex.clear();
    }

    static bool seal_acert_artifact(
        PortableAcertArtifact& artifact,
        const std::array<unsigned char, 32>& ed25519_seed
    ) {
        EVP_PKEY* pkey = nullptr;
        if (!derive_ed25519_keypair_from_seed(ed25519_seed, artifact.signer_pubkey_hex, &pkey)) {
            return false;
        }
        const std::string body = serialize_canonical_body(artifact);
        artifact.canonical_body_sha256 = sha256_hex(body);

        EVP_MD_CTX* mctx = EVP_MD_CTX_new();
        unsigned char sig[64];
        size_t sig_len = sizeof(sig);
        const bool ok = (mctx != nullptr &&
                         EVP_DigestSignInit(mctx, nullptr, nullptr, nullptr, pkey) == 1 &&
                         EVP_DigestSign(mctx, sig, &sig_len,
                                        reinterpret_cast<const unsigned char*>(body.data()), body.size()) == 1 &&
                         sig_len == 64);
        if (mctx) EVP_MD_CTX_free(mctx);
        EVP_PKEY_free(pkey);
        if (!ok) return false;
        artifact.ed25519_signature_hex = bytes_to_hex(sig, 64);
        return true;
    }

    static std::string serialize_full_acert_file(const PortableAcertArtifact& a) {
        std::ostringstream oss;
        const std::string body = serialize_canonical_body(a);
        const std::string body_sha = a.canonical_body_sha256.empty() ? sha256_hex(body) : a.canonical_body_sha256;
        oss << body
            << "SOVEREIGNSIG_BODY_SHA256=" << body_sha << "\n"
            << "SOVEREIGNSIG_ED25519_PUB=" << a.signer_pubkey_hex << "\n"
            << "SOVEREIGNSIG_ED25519_SIG=" << a.ed25519_signature_hex << "\n";
        return oss.str();
    }

    static bool parse_acert_file_text(const std::string& text, PortableAcertArtifact& out) {
        out = PortableAcertArtifact{};
        std::istringstream iss(text);
        std::string line;
        while (std::getline(iss, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.empty()) continue;
            const size_t eq = line.find('=');
            if (eq == std::string::npos) return false;
            const std::string k = line.substr(0, eq);
            const std::string v = line.substr(eq + 1);

            if (k == "ACERT_FORMAT") out.format_version = v;
            else if (k == "CLAIM_ID") { if (!hex_decode_str(v, out.claim_identity)) return false; }
            else if (k == "FORMAL_PROP") { if (!hex_decode_str(v, out.formal_proposition)) return false; }
            else if (k == "SOURCE_PATH") { if (!hex_decode_str(v, out.source_path)) return false; }
            else if (k == "SOURCE_SHA256") out.source_sha256 = v;
            else if (k == "DEP_CLOSURE_SHA256") out.dep_closure_sha256 = v;
            else if (k == "SEMANTIC_VERSION") { if (!hex_decode_str(v, out.semantic_version)) return false; }
            else if (k == "PROOF_CALCULUS") out.proof_calculus = v;
            else if (k == "CHECKER_IDENTITY") out.checker_identity = v;
            else if (k == "VERIFICATION_POLICY") out.verification_policy = v;
            else if (k == "ROCQ_SOUNDNESS_SHA256") out.rocq_soundness_sha256 = v;
            else if (k == "CAKE_LPR_CHECKED") out.cake_lpr_externally_checked = (std::atoi(v.c_str()) != 0);
            else if (k == "CAKE_PB_CHECKED") out.cake_pb_externally_checked = (std::atoi(v.c_str()) != 0);
            else if (k == "CAKE_VIPR_CHECKED") out.cake_vipr_externally_checked = (std::atoi(v.c_str()) != 0);
            else if (k == "ROCQ_REF_CHECKED") out.rocq_ref_checked = (std::atoi(v.c_str()) != 0);
            else if (k == "AXIS_Q_VERDICT") out.axis_q_verdict = std::atoll(v.c_str());
            else if (k == "ASSUMPTIONS") { if (!hex_decode_str(v, out.assumptions_summary)) return false; }
            else if (k == "LIMITATIONS") { if (!hex_decode_str(v, out.coverage_limitations)) return false; }
            else if (k == "BOOL_ROOT_LIT") out.bool_root_lit = std::atoi(v.c_str());
            else if (k == "DAG_NODE") {
                std::istringstream ls(v);
                std::string t0, t1, t2, t3;
                if (!std::getline(ls, t0, ',') || !std::getline(ls, t1, ',') ||
                    !std::getline(ls, t2, ',') || !std::getline(ls, t3, ',')) return false;
                out.bool_dag.push_back(BoolAstNode{
                    std::atoi(t0.c_str()),
                    static_cast<BoolGateOp>(std::atoi(t1.c_str())),
                    std::atoi(t2.c_str()),
                    std::atoi(t3.c_str())
                });
            }
            else if (k == "DIMACS_CNF_HEX") { if (!hex_decode_str(v, out.dimacs_cnf_text)) return false; }
            else if (k == "ASCII_LRAT_HEX") { if (!hex_decode_str(v, out.ascii_lrat_text)) return false; }
            else if (k == "FROW") {
                std::istringstream ls(v);
                std::string tok;
                if (!std::getline(ls, tok, ',')) return false;
                LinearInequalityRow r{};
                r.rhs_dec = tok;
                while (std::getline(ls, tok, ',')) r.coeffs_dec.push_back(tok);
                out.farkas_rows.push_back(std::move(r));
            }
            else if (k == "FSTEP") {
                std::istringstream ls(v);
                std::string tok;
                if (!std::getline(ls, tok, ',')) return false;
                FarkasCgStep st{};
                st.cg_divisor_dec = tok;
                while (std::getline(ls, tok, ',')) {
                    const size_t cl = tok.find(':');
                    if (cl == std::string::npos) return false;
                    st.row_weights.push_back({static_cast<size_t>(std::atoll(tok.substr(0, cl).c_str())), tok.substr(cl + 1)});
                }
                out.farkas_steps.push_back(std::move(st));
            }
            else if (k == "SYNTACTIC_SMT2_HEX") { if (!hex_decode_str(v, out.syntactic_smt2_text)) return false; }
            else if (k == "POLY_META") {
                std::istringstream ls(v);
                std::string mb_s, l_s, r_s, cnt_s;
                if (!std::getline(ls, mb_s, ',') || !std::getline(ls, l_s, ',') ||
                    !std::getline(ls, r_s, ',') || !std::getline(ls, cnt_s, ',')) return false;
                out.poly_mod_bits = static_cast<uint8_t>(std::strtoul(mb_s.c_str(), nullptr, 10));
                out.poly_lhs_idx = static_cast<uint32_t>(std::strtoul(l_s.c_str(), nullptr, 10));
                out.poly_rhs_idx = static_cast<uint32_t>(std::strtoul(r_s.c_str(), nullptr, 10));
            }
            else if (k == "POLY_PRIME_MOD") out.poly_prime_mod = std::strtoull(v.c_str(), nullptr, 10);
            else if (k == "PNODE") {
                std::istringstream ls(v);
                std::string op_s, l_s, r_s, imm_s;
                if (!std::getline(ls, op_s, ',') || !std::getline(ls, l_s, ',') ||
                    !std::getline(ls, r_s, ',') || !std::getline(ls, imm_s, ',')) return false;
                out.poly_nodes.push_back(PolyRingNode{
                    static_cast<PolyOp>(std::strtoul(op_s.c_str(), nullptr, 10)),
                    static_cast<uint32_t>(std::strtoul(l_s.c_str(), nullptr, 10)),
                    static_cast<uint32_t>(std::strtoul(r_s.c_str(), nullptr, 10)),
                    std::strtoull(imm_s.c_str(), nullptr, 10)
                });
            }
            else if (k == "METAMATH_TARGET_LABEL") { if (!hex_decode_str(v, out.metamath_target_label)) return false; }
            else if (k == "METAMATH_DB_HEX") { if (!hex_decode_str(v, out.metamath_db_text)) return false; }
            else if (k == "HAS_COMP_DEP_BOUND") out.has_compositional_dep_bound = (std::atoi(v.c_str()) != 0);
            else if (k == "REQ_DEP_BOUNDS") {
                const size_t cm = v.find(',');
                if (cm == std::string::npos) return false;
                out.required_dep_lower_bound = std::atoll(v.substr(0, cm).c_str());
                out.required_dep_upper_bound = std::atoll(v.substr(cm + 1).c_str());
            }
            else if (k == "EST_BOUNDS") {
                const size_t cm = v.find(',');
                if (cm == std::string::npos) return false;
                out.established_lower_bound = std::atoll(v.substr(0, cm).c_str());
                out.established_upper_bound = std::atoll(v.substr(cm + 1).c_str());
            }
            else if (k == "DEP_LINK") {
                std::istringstream ls(v);
                std::string c_hex, sha, lo_s, hi_s;
                if (!std::getline(ls, c_hex, ',') || !std::getline(ls, sha, ',') ||
                    !std::getline(ls, lo_s, ',') || !std::getline(ls, hi_s, ',')) return false;
                AcertDependencyLink dl{};
                if (!hex_decode_str(c_hex, dl.lemma_claim_id)) return false;
                dl.lemma_acert_sha256 = sha;
                dl.guaranteed_lower_bound = std::atoll(lo_s.c_str());
                dl.guaranteed_upper_bound = std::atoll(hi_s.c_str());
                out.dependencies.push_back(std::move(dl));
            }
            else if (k == "SOVEREIGNSIG_BODY_SHA256") out.canonical_body_sha256 = v;
            else if (k == "SOVEREIGNSIG_ED25519_PUB") out.signer_pubkey_hex = v;
            else if (k == "SOVEREIGNSIG_ED25519_SIG") out.ed25519_signature_hex = v;
        }
        // Section 3 Orthogonality: unsigned .acert files are syntactically valid!
        return !out.claim_identity.empty();
    }

    // Offline verification: ZERO network, ZERO Aventine account.
    // Section 3 Mandate: Evaluates mathematical validity AND cryptographic signature ORTHOGONALLY!
    // An unsigned .acert can have mathematical_verdict == 1 (VALID); a validly signed .acert
    // can have mathematical_verdict == -9710 (INVALID). Never conflate the two dimensions.
    static AcertOfflineVerificationReport verify_acert_offline(
        const PortableAcertArtifact& a,
        const std::unordered_set<std::string>& revoked_checker_ids = {},
        const std::string& expected_live_source_sha256 = "",
        bool require_cryptographic_signature = false
    ) {
        AcertOfflineVerificationReport rep{};
        if (a.format_version != "aegiscert-acert-v1" || a.claim_identity.empty()) {
            rep.mathematical_verdict = -9731;
            rep.overall_verdict = -9731;
            rep.detail = "Incomplete or unsupported .acert header";
            return rep;
        }

        // Dimension A: Content Integrity Manifest & Optional SovereignSig Ed25519 Signature
        const std::string body = serialize_canonical_body(a);
        const bool body_digest_ok = (!a.canonical_body_sha256.empty() && sha256_hex(body) == a.canonical_body_sha256);
        if (a.signer_pubkey_hex.empty() && a.ed25519_signature_hex.empty()) {
            rep.signature_present = false;
            rep.signature_valid = false;
            rep.signature_status = body_digest_ok ? "NOT_PRESENT" : "BODY_DIGEST_MISMATCH";
        } else {
            rep.signature_present = true;
            std::vector<unsigned char> pub_bytes, sig_bytes;
            bool sig_ok = false;
            if (body_digest_ok &&
                hex_to_bytes(a.signer_pubkey_hex, pub_bytes) && pub_bytes.size() == 32 &&
                hex_to_bytes(a.ed25519_signature_hex, sig_bytes) && sig_bytes.size() == 64) {
                EVP_PKEY* pub_key = EVP_PKEY_new_raw_public_key(EVP_PKEY_ED25519, nullptr, pub_bytes.data(), pub_bytes.size());
                EVP_MD_CTX* mctx = EVP_MD_CTX_new();
                sig_ok = (pub_key != nullptr && mctx != nullptr &&
                          EVP_DigestVerifyInit(mctx, nullptr, nullptr, nullptr, pub_key) == 1 &&
                          EVP_DigestVerify(mctx, sig_bytes.data(), sig_bytes.size(),
                                           reinterpret_cast<const unsigned char*>(body.data()), body.size()) == 1);
                if (mctx) EVP_MD_CTX_free(mctx);
                if (pub_key) EVP_PKEY_free(pub_key);
            }
            rep.signature_valid = sig_ok;
            rep.signature_status = sig_ok ? "VALID" : "INVALID";
        }

        // Dimension B: Compositional Dependency Bounds
        if (a.has_compositional_dep_bound) {
            if (a.dependencies.empty()) {
                rep.dependency_verdict = -9733;
            } else {
                for (const auto& d : a.dependencies) {
                    if (d.guaranteed_lower_bound < a.required_dep_lower_bound ||
                        d.guaranteed_upper_bound > a.required_dep_upper_bound) {
                        rep.dependency_verdict = -9733;
                        break;
                    }
                }
            }
        }

        // Dimension C: Mathematical Proof & Translation Verification (ALWAYS runs even if unsigned/bad sig!)
        if (revoked_checker_ids.find(a.checker_identity) != revoked_checker_ids.end()) {
            rep.mathematical_verdict = -9732;
        } else if (a.axis_q_verdict != 1) {
            rep.mathematical_verdict = a.axis_q_verdict;
        } else if (rep.dependency_verdict != 1) {
            rep.mathematical_verdict = rep.dependency_verdict;
        } else if (a.proof_calculus == "TSEITIN_LRAT_RUP_V1") {
            std::vector<CnfClause> clauses;
            std::vector<LratStep> steps;
            if (!AegisCertLratAndTranslationVerifier::parse_dimacs_cnf(a.dimacs_cnf_text, clauses) ||
                !AegisCertLratAndTranslationVerifier::parse_ascii_lrat(a.ascii_lrat_text, steps)) {
                rep.mathematical_verdict = -9731;
            } else {
                // AL-DEV-855 (P0-A5): Fail closed on empty bool_dag or zero bool_root_lit for TSEITIN_LRAT_RUP_V1!
                if (a.bool_dag.empty() || a.bool_root_lit == 0) {
                    rep.translation_verdict = -9715;
                } else if (!AegisCertLratAndTranslationVerifier::verify_tseitin_translation_soundness(
                        a.bool_dag, a.bool_root_lit, clauses)) {
                    rep.translation_verdict = -9715;
                }
                if (rep.translation_verdict != 1) {
                    rep.mathematical_verdict = -9715;
                } else if (!AegisCertLratAndTranslationVerifier::verify_lrat_certificate(clauses, steps)) {
                    rep.mathematical_verdict = -9710;
                } else {
                    rep.mathematical_verdict = 1;
                }
            }
        } else if (a.proof_calculus == "FARKAS_CG_BIGNUM_V1") {
            uint64_t bn_fb = 0;
            rep.mathematical_verdict = AegisCertFarkasCgVerifier::verify_farkas_cg_certificate(
                a.farkas_rows, a.farkas_steps, bn_fb
            );
        } else if (a.proof_calculus == "POLY_RING_Z_MOD2W_V1") {
            rep.mathematical_verdict = AegisCertPolyRingVerifier::verify_polynomial_identity(
                a.poly_nodes, a.poly_lhs_idx, a.poly_rhs_idx, a.poly_mod_bits
            );
        } else if (a.proof_calculus == "POLY_RING_PRIME_MOD_V1") {
            rep.mathematical_verdict = AegisCertPackedPolyNmodVerifier::verify_prime_mod_polynomial_identity(
                a.poly_nodes, a.poly_lhs_idx, a.poly_rhs_idx, a.poly_prime_mod
            );
        } else if (a.proof_calculus == "METAMATH_MM_V1") {
            rep.mathematical_verdict = a.metamath_db_text.empty()
                ? -9710
                : AegisCertMetamathVerifier::verify_database(a.metamath_db_text, a.metamath_target_label);
        } else if (a.proof_calculus == "SYNTACTIC_FALSE_V1") {
            rep.mathematical_verdict = AegisCertLratAndTranslationVerifier::verify_syntactic_top_level_assert_false(a.syntactic_smt2_text)
                ? 1 : -9710;
        } else {
            rep.mathematical_verdict = -9717;
        }

        // Dimension D: Source Applicability
        if (!expected_live_source_sha256.empty()) {
            if (expected_live_source_sha256 == a.source_sha256) {
                rep.applicability_verdict = 1;
                rep.source_identity_status = "MATCH";
            } else {
                rep.applicability_verdict = -9734;
                rep.source_identity_status = "DRIFT_MISMATCH";
            }
        }

        // Combine overall verdict according to explicit policy while preserving orthogonal fields!
        if (!body_digest_ok || rep.signature_status == "INVALID") {
            rep.overall_verdict = -9730;
            rep.detail = "Cryptographic signature or body integrity invalid (mathematical verdict evaluated separately)";
        } else if (require_cryptographic_signature && !rep.signature_present) {
            rep.overall_verdict = -9730;
            rep.detail = "Policy requires SovereignSig signature, but certificate is unsigned";
        } else if (rep.mathematical_verdict != 1) {
            rep.overall_verdict = rep.mathematical_verdict;
            rep.detail = "Mathematical or dependency validation failed";
        } else if (rep.applicability_verdict != 1) {
            rep.overall_verdict = rep.applicability_verdict;
            rep.detail = "Mathematical proof VALID, but deployed source SHA-256 drifted from certified source";
        } else {
            rep.overall_verdict = 1;
            rep.detail = rep.signature_present
                ? "Mathematical proof VALID and SovereignSig Ed25519 VALID (offline, zero network)"
                : "Mathematical proof VALID (unsigned certificate; SovereignSig NOT_PRESENT)";
        }
        return rep;
    }

    // Lifecycle Blast-Radius Scanner: finds all .acert files impacted by a compromised checker ID
    static std::vector<std::string> scan_revocation_blast_radius(
        const std::filesystem::path& acert_dir,
        const std::string& compromised_checker_id
    ) {
        std::vector<std::string> affected_claims;
        if (!std::filesystem::exists(acert_dir)) return affected_claims;
        for (const auto& ent : std::filesystem::recursive_directory_iterator(acert_dir)) {
            if (!ent.is_regular_file() || ent.path().extension() != ".acert") continue;
            std::ifstream f(ent.path(), std::ios::binary);
            std::ostringstream ss;
            ss << f.rdbuf();
            PortableAcertArtifact art{};
            if (parse_acert_file_text(ss.str(), art) && art.checker_identity == compromised_checker_id) {
                affected_claims.push_back(art.claim_identity + " (" + ent.path().filename().generic_string() + ")");
            }
        }
        std::sort(affected_claims.begin(), affected_claims.end());
        return affected_claims;
    }
};

// ==============================================================================
// 6. AUTOMATED AVENTINE ASSURANCE PASSPORT (AL-CAP-0087)
//    Dynamically generated from live .acert verification; auto-withdrawn on source
//    drift; enforces LEG/BRD trademark & non-endorsement wording guardrails.
// ==============================================================================
struct AssurancePassportRecord {
    std::string passport_status = "REJECTED"; // ACTIVE_VERIFIED | WITHDRAWN_SOURCE_DRIFT | REVOKED_CHECKER | REJECTED_INVALID_PROOF
    std::string claim_identity;
    std::string source_sha256;
    std::string acert_body_sha256;
    std::string signature_status;
    std::vector<std::string> permissible_credentials;
    std::string paid_third_party_human_audit = "NOT_PERFORMED";
    std::string external_org_certification = "NOT_CLAIMED";
    ImplementationCorrespondenceRecord correspondence{};
};

class AegisCertAssurancePassport {
public:
    static AssurancePassportRecord generate_passport(
        const PortableAcertArtifact& art,
        const AcertOfflineVerificationReport& rep
    ) {
        AssurancePassportRecord p{};
        p.claim_identity = art.claim_identity;
        p.source_sha256 = art.source_sha256;
        p.acert_body_sha256 = art.canonical_body_sha256;
        p.signature_status = rep.signature_status;

        if (rep.mathematical_verdict == -9732) {
            p.passport_status = "REVOKED_CHECKER";
            return p;
        }
        if (rep.mathematical_verdict != 1 || rep.signature_status == "INVALID" || rep.signature_status == "BODY_DIGEST_MISMATCH") {
            p.passport_status = "REJECTED_INVALID_PROOF";
            return p;
        }
        if (rep.applicability_verdict == -9734) {
            // Auto-withdraw credentials immediately if live source drifted!
            p.passport_status = "WITHDRAWN_SOURCE_DRIFT";
            return p;
        }

        p.passport_status = "ACTIVE_VERIFIED";
        p.permissible_credentials.push_back("Mathematical evidence validated offline by AegisCert Native C++20 checker");
        p.permissible_credentials.push_back("Inference rules formally proven using The Rocq Prover 9.1.1 (coqchk kernel verified)");
        if (art.rocq_ref_checked) {
            p.permissible_credentials.push_back("Proof certificate cross-checked by Gallina-extracted AegisCert Reference checker");
        }
        if (art.cake_lpr_externally_checked) {
            p.permissible_credentials.push_back("Proof certificate checked by formally verified external checker CakeML cake_lpr");
        }
        if (art.cake_pb_externally_checked) {
            p.permissible_credentials.push_back("Pseudo-Boolean proof checked by HOL4-extracted CakeML cake_pb");
        }
        if (art.cake_vipr_externally_checked) {
            p.permissible_credentials.push_back("MILP certificate cross-checked by CakeML cake_vipr and ZIB viprchk");
        }
        if (art.proof_calculus == "METAMATH_MM_V1") {
            p.permissible_credentials.push_back("Metamath database verified offline by <250-LOC AegisCert Metamath TCB");
        }
        if (rep.signature_valid) {
            p.permissible_credentials.push_back("Evidence envelope cryptographically sealed via SovereignSig Ed25519");
        }
        return p;
    }

    static std::string render_passport_svg(const AssurancePassportRecord& p) {
        const bool active = (p.passport_status == "ACTIVE_VERIFIED");
        const char* color = active ? "#10B981" : "#EF4444";
        std::ostringstream svg;
        svg << "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"540\" height=\"56\" role=\"img\" aria-label=\"Aventine Assurance Passport\">\n"
            << "  <rect width=\"540\" height=\"56\" rx=\"6\" fill=\"#0F172A\"/>\n"
            << "  <rect x=\"4\" y=\"4\" width=\"8\" height=\"48\" rx=\"3\" fill=\"" << color << "\"/>\n"
            << "  <text x=\"22\" y=\"24\" fill=\"#F8FAFC\" font-family=\"monospace\" font-size=\"13\" font-weight=\"bold\">AVENTINE ASSURANCE PASSPORT: " << p.passport_status << "</text>\n"
            << "  <text x=\"22\" y=\"43\" fill=\"#94A3B8\" font-family=\"monospace\" font-size=\"11\">Claim: " << p.claim_identity.substr(0, 32)
            << " | Org Cert: " << p.external_org_certification << "</text>\n"
            << "</svg>\n";
        return svg.str();
    }
};

} // namespace Aegis::Cert

#endif // AEGISCERT_KERNEL_HPP_INCLUDED
