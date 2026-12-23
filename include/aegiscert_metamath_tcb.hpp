// @doc_ref: DOC-117 | @work_order: AL-DEV-645 (AL-CAP-0080, AL-CAP-0087)
// Clean-Room < 250-LOC Zero-I/O Metamath (.mm) Verifier TCB.
// Strict Rule 6: Zero em-dashes and zero en-dashes.
#ifndef AEGISCERT_METAMATH_TCB_HPP_INCLUDED
#define AEGISCERT_METAMATH_TCB_HPP_INCLUDED

#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace Aegis::Cert {

class AegisCertMetamathVerifier {
    using TokSeq = std::vector<std::string>;
    using DisjPair = std::pair<std::string, std::string>;
    struct Hyp { std::string label; bool is_float = false; TokSeq expr; };
    struct Assertion { bool is_theorem = false; TokSeq expr; std::vector<Hyp> mand_hyps; std::set<DisjPair> mand_disj; };
    struct Scope { std::set<std::string> vars; std::map<std::string, std::string> var_float_lbl; std::vector<Hyp> hyps; std::set<DisjPair> disj; };
    static DisjPair mk_pair(const std::string& a, const std::string& b) { return (a < b) ? DisjPair{a, b} : DisjPair{b, a}; }
    static TokSeq apply_subst(const TokSeq& e, const std::map<std::string, TokSeq>& sub) {
        TokSeq out;
        for (const auto& t : e) {
            auto it = sub.find(t);
            if (it != sub.end()) out.insert(out.end(), it->second.begin(), it->second.end());
            else out.push_back(t);
        }
        return out;
    }
    static bool tokenize(const std::string& src, TokSeq& toks) {
        toks.clear(); TokSeq raw; std::string cur;
        for (unsigned char c : src) {
            if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f') {
                if (!cur.empty()) { raw.push_back(std::move(cur)); cur.clear(); }
            } else if (c < 32 || c > 126) return false;
            else cur.push_back(static_cast<char>(c));
        }
        if (!cur.empty()) raw.push_back(std::move(cur));
        bool in_c = false;
        for (const auto& t : raw) {
            if (!in_c) { if (t == "$(") in_c = true; else if (t == "$)") return false; else toks.push_back(t); }
            else { if (t == "$)") in_c = false; else if (t == "$(") return false; }
        }
        return !in_c;
    }
public:
    static int64_t verify_database(const std::string& mm_text, const std::string& required_thm = "") {
        TokSeq toks;
        if (!tokenize(mm_text, toks)) return -9710;
        std::set<std::string> consts;
        std::map<std::string, Hyp> global_hyps;
        std::map<std::string, Assertion> assertions;
        std::vector<Scope> scopes(1);
        auto is_var = [&](const std::string& s) { for (const auto& sc : scopes) if (sc.vars.count(s)) return true; return false; };
        auto find_float = [&](const std::string& v, std::string& out_lbl) {
            for (auto it = scopes.rbegin(); it != scopes.rend(); ++it) {
                auto f = it->var_float_lbl.find(v);
                if (f != it->var_float_lbl.end()) { out_lbl = f->second; return true; }
            }
            return false;
        };
        auto fresh_sym = [&](const std::string& s) {
            return !s.empty() && s[0] != '$' && !consts.count(s) && !is_var(s) && !assertions.count(s) && !global_hyps.count(s);
        };
        size_t i = 0, n = toks.size();
        while (i < n) {
            const std::string& t = toks[i++];
            if (t == "${") { scopes.emplace_back(); continue; }
            if (t == "$}") { if (scopes.size() <= 1) return -9710; scopes.pop_back(); continue; }
            if (t == "$c" || t == "$v") {
                if (t == "$c" && scopes.size() != 1) return -9710;
                size_t cnt = 0;
                while (i < n && toks[i] != "$.") {
                    const std::string& s = toks[i++];
                    if (!fresh_sym(s)) return -9710;
                    if (t == "$c") consts.insert(s); else scopes.back().vars.insert(s);
                    ++cnt;
                }
                if (i >= n || cnt == 0) return -9710;
                ++i; continue;
            }
            if (t == "$d") {
                TokSeq dv;
                while (i < n && toks[i] != "$.") {
                    const std::string& v = toks[i++];
                    if (!is_var(v) || std::find(dv.begin(), dv.end(), v) != dv.end()) return -9710;
                    dv.push_back(v);
                }
                if (i >= n || dv.size() < 2) return -9710;
                ++i;
                for (size_t a = 0; a < dv.size(); ++a)
                    for (size_t b = a + 1; b < dv.size(); ++b) scopes.back().disj.insert(mk_pair(dv[a], dv[b]));
                continue;
            }
            if (!fresh_sym(t) || i >= n) return -9710;
            const std::string lbl = t;
            const std::string kw = toks[i++];
            if (kw == "$f") {
                if (i + 2 >= n || toks[i + 2] != "$.") return -9710;
                const std::string& tc = toks[i], &vr = toks[i + 1];
                std::string prev_lbl;
                if (!consts.count(tc) || !is_var(vr) || find_float(vr, prev_lbl)) return -9710;
                i += 3;
                Hyp h{lbl, true, {tc, vr}};
                scopes.back().var_float_lbl[vr] = lbl;
                scopes.back().hyps.push_back(h);
                global_hyps[lbl] = h;
                continue;
            }
            if (kw == "$e") {
                TokSeq ex;
                while (i < n && toks[i] != "$.") {
                    if (!consts.count(toks[i]) && !is_var(toks[i])) return -9710;
                    ex.push_back(toks[i++]);
                }
                if (i >= n || ex.empty() || !consts.count(ex[0])) return -9710;
                ++i;
                Hyp h{lbl, false, std::move(ex)};
                scopes.back().hyps.push_back(h);
                global_hyps[lbl] = h;
                continue;
            }
            if (kw != "$a" && kw != "$p") return -9710;
            const std::string end_expr = (kw == "$a") ? "$." : "$=";
            TokSeq ex;
            while (i < n && toks[i] != end_expr) {
                if (!consts.count(toks[i]) && !is_var(toks[i])) return -9710;
                ex.push_back(toks[i++]);
            }
            if (i >= n || ex.empty() || !consts.count(ex[0])) return -9710;
            ++i;
            std::set<std::string> mand_vars;
            for (const auto& s : ex) if (is_var(s)) mand_vars.insert(s);
            for (const auto& sc : scopes)
                for (const auto& h : sc.hyps)
                    if (!h.is_float) for (const auto& s : h.expr) if (is_var(s)) mand_vars.insert(s);
            for (const auto& mv : mand_vars) { std::string fl; if (!find_float(mv, fl)) return -9710; }
            Assertion asrt{kw == "$p", ex, {}, {}};
            std::set<DisjPair> caller_disj;
            for (const auto& sc : scopes) {
                for (const auto& h : sc.hyps)
                    if (!h.is_float || mand_vars.count(h.expr[1])) asrt.mand_hyps.push_back(h);
                for (const auto& dp : sc.disj) {
                    caller_disj.insert(dp);
                    if (mand_vars.count(dp.first) && mand_vars.count(dp.second)) asrt.mand_disj.insert(dp);
                }
            }
            if (kw == "$p") {
                TokSeq pf;
                while (i < n && toks[i] != "$.") pf.push_back(toks[i++]);
                if (i >= n || pf.empty()) return -9710;
                ++i;
                std::vector<TokSeq> stack, saved;
                auto exec_label = [&](const std::string& slbl) -> bool {
                    auto hit = global_hyps.find(slbl);
                    if (hit != global_hyps.end()) {
                        bool active = false;
                        for (const auto& sc : scopes) for (const auto& h : sc.hyps) if (h.label == slbl) active = true;
                        if (!active) return false;
                        stack.push_back(hit->second.expr);
                        return true;
                    }
                    auto ait = assertions.find(slbl);
                    if (ait == assertions.end()) return false;
                    const Assertion& ca = ait->second;
                    const size_t m = ca.mand_hyps.size();
                    if (stack.size() < m) return false;
                    const size_t base = stack.size() - m;
                    std::map<std::string, TokSeq> sub;
                    for (size_t k = 0; k < m; ++k) {
                        if (ca.mand_hyps[k].is_float) {
                            if (stack[base + k].empty() || stack[base + k][0] != ca.mand_hyps[k].expr[0]) return false;
                            sub[ca.mand_hyps[k].expr[1]] = TokSeq(stack[base + k].begin() + 1, stack[base + k].end());
                        }
                    }
                    for (size_t k = 0; k < m; ++k)
                        if (!ca.mand_hyps[k].is_float && apply_subst(ca.mand_hyps[k].expr, sub) != stack[base + k]) return false;
                    for (const auto& dp : ca.mand_disj) {
                        for (const auto& sx : sub[dp.first]) if (is_var(sx))
                            for (const auto& sy : sub[dp.second]) if (is_var(sy))
                                if (sx == sy || !caller_disj.count(mk_pair(sx, sy))) return false;
                    }
                    stack.erase(stack.begin() + static_cast<std::ptrdiff_t>(base), stack.end());
                    stack.push_back(apply_subst(ca.expr, sub));
                    return true;
                };
                if (pf[0] == "(") {
                    size_t p = 1;
                    TokSeq extra;
                    while (p < pf.size() && pf[p] != ")") extra.push_back(pf[p++]);
                    if (p >= pf.size() || p + 1 >= pf.size()) return -9710;
                    ++p;
                    uint64_t acc = 0;
                    const size_t kh = asrt.mand_hyps.size(), me = extra.size();
                    for (; p < pf.size(); ++p) {
                        for (char c : pf[p]) {
                            if (c >= 'U' && c <= 'Y') {
                                if (acc > (UINT64_MAX - 5) / 5) return -9710;
                                acc = acc * 5 + static_cast<uint64_t>(c - 'U' + 1);
                            } else if (c >= 'A' && c <= 'T') {
                                if (acc > (UINT64_MAX - 20) / 20) return -9710;
                                const uint64_t idx = acc * 20 + static_cast<uint64_t>(c - 'A' + 1);
                                acc = 0;
                                if (idx >= 1 && idx <= kh) stack.push_back(asrt.mand_hyps[idx - 1].expr);
                                else if (idx > kh && idx <= kh + me) { if (!exec_label(extra[idx - kh - 1])) return -9710; }
                                else {
                                    const uint64_t sv = idx - kh - me - 1;
                                    if (sv >= saved.size()) return -9710;
                                    stack.push_back(saved[sv]);
                                }
                            } else if (c == 'Z') {
                                if (acc != 0 || stack.empty()) return -9710;
                                saved.push_back(stack.back());
                            } else return -9710;
                        }
                    }
                    if (acc != 0) return -9710;
                } else {
                    for (const auto& sl : pf) if (!exec_label(sl)) return -9710;
                }
                if (stack.size() != 1 || stack[0] != ex) return -9710;
            }
            assertions[lbl] = std::move(asrt);
        }
        if (scopes.size() != 1) return -9710;
        if (!required_thm.empty()) {
            auto it = assertions.find(required_thm);
            if (it == assertions.end() || !it->second.is_theorem) return -9710;
        }
        return 1;
    }
};

} // namespace Aegis::Cert
#endif
