// @doc_ref: DOC-117 | @work_order: AL-DEV-668 (SPEC-AEGIS-FLINT-CLEANROOM-01)
// ==============================================================================
// AEGISCERT CLEAN-ROOM PACKED MONOMIAL & PREINV PRIME-MOD TCB (< 250 LOC)
// Strictly < 250 LOC. Zero filesystem I/O. Zero subprocesses. Zero sockets.
// Clean-room authored from 0x09-locked math specs (Math-1102, Math-3101):
//   1. Monagan-Pearce (2007) 4-Var Guard-Bit Packed 64-Bit Monomials (0x8000/lane)
//   2. Moller-Granlund (2011) Division-Free Precomputed Reciprocal Mod-p Engine
// Machine-checked soundness: packages/aegis-cert/rocq/AegisCertSoundness.v
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGISCERT_PACKED_POLY_NMOD_TCB_HPP_INCLUDED
#define AEGISCERT_PACKED_POLY_NMOD_TCB_HPP_INCLUDED

#include "aegiscert_core_tcb.hpp"

namespace Aegis::Cert {

struct PreinvNmod64 {
    uint64_t n = 0;
    uint64_t norm_shift = 0;
    uint64_t n_norm = 0;
    uint64_t ninv = 0;

    static bool init(uint64_t modulus, PreinvNmod64& out, uint64_t corrupt_ninv_delta = 0) noexcept {
        if (modulus < 2ULL) return false;
        out.n = modulus;
        out.norm_shift = static_cast<uint64_t>(__builtin_clzll(modulus));
        out.n_norm = modulus << out.norm_shift;
        const unsigned __int128 num = (~static_cast<unsigned __int128>(0)) - static_cast<unsigned __int128>(out.n_norm);
        out.ninv = static_cast<uint64_t>(num / static_cast<unsigned __int128>(out.n_norm)) + corrupt_ninv_delta;
        return true;
    }

    uint64_t reduce_u128(uint64_t hi_unshifted, uint64_t lo_unshifted) const noexcept {
        const unsigned __int128 u = (static_cast<unsigned __int128>(hi_unshifted) << 64u) | lo_unshifted;
        const unsigned __int128 u_norm = u << norm_shift;
        const uint64_t u1 = static_cast<uint64_t>(u_norm >> 64u);
        const uint64_t u0 = static_cast<uint64_t>(u_norm);
        const unsigned __int128 qm = static_cast<unsigned __int128>(u1) * static_cast<unsigned __int128>(ninv) + u_norm;
        uint64_t q1 = static_cast<uint64_t>(qm >> 64u) + 1ULL;
        uint64_t r = u0 - q1 * n_norm;
        if (r > static_cast<uint64_t>(qm)) r += n_norm;
        if (r >= n_norm) r -= n_norm;
        return r >> norm_shift;
    }

    uint64_t norm_u64(uint64_t a) const noexcept {
        if (a < n) return a;
        return reduce_u128(0ULL, a);
    }

    uint64_t add_mod(uint64_t a, uint64_t b) const noexcept {
        const uint64_t diff = n - b;
        return (a >= diff) ? (a - diff) : (a + b);
    }

    uint64_t sub_mod(uint64_t a, uint64_t b) const noexcept {
        return (a >= b) ? (a - b) : (n - (b - a));
    }

    uint64_t neg_mod(uint64_t a) const noexcept {
        return (a == 0ULL) ? 0ULL : (n - a);
    }

    uint64_t mul_mod(uint64_t a, uint64_t b) const noexcept {
        const unsigned __int128 prod = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
        const unsigned __int128 p_shifted = prod << norm_shift;
        const uint64_t u1 = static_cast<uint64_t>(p_shifted >> 64u);
        const uint64_t u0 = static_cast<uint64_t>(p_shifted);
        const unsigned __int128 qm = static_cast<unsigned __int128>(u1) * static_cast<unsigned __int128>(ninv) + p_shifted;
        uint64_t q1 = static_cast<uint64_t>(qm >> 64u) + 1ULL;
        uint64_t r = u0 - q1 * n_norm;
        if (r > static_cast<uint64_t>(qm)) r += n_norm;
        if (r >= n_norm) r -= n_norm;
        return r >> norm_shift;
    }
};

struct PackedMonom4Var64 {
    static constexpr uint64_t kGuardMask = 0x8000800080008000ULL;
    uint64_t word = 0ULL;

    static bool from_var(uint32_t var_idx, uint16_t exp, PackedMonom4Var64& out) noexcept {
        if (var_idx >= 4u || exp >= 32768u) return false;
        out.word = static_cast<uint64_t>(exp) << (var_idx * 16u);
        return (out.word & kGuardMask) == 0ULL;
    }

    static bool mul_checked(
        PackedMonom4Var64 a, PackedMonom4Var64 b, PackedMonom4Var64& out,
        uint32_t max_deg = 64u, uint64_t guard_mask = kGuardMask
    ) noexcept {
        const uint64_t s = a.word + b.word;
        if ((s & guard_mask) != 0ULL) return false;
        const uint32_t d = static_cast<uint32_t>((s & 0x7FFFULL) + ((s >> 16u) & 0x7FFFULL) +
                                                 ((s >> 32u) & 0x7FFFULL) + ((s >> 48u) & 0x7FFFULL));
        if (d > max_deg) return false;
        out.word = s;
        return true;
    }
};

class AegisCertPackedPolyNmodVerifier {
public:
    struct Term { uint64_t monom = 0ULL; uint64_t coeff = 0ULL; };
    using PackedPoly = std::vector<Term>;

    static void canonicalize_in_place(PackedPoly& p, const PreinvNmod64& mod) {
        if (p.empty()) return;
        std::sort(p.begin(), p.end(), [](const Term& a, const Term& b) { return a.monom < b.monom; });
        size_t wr = 0;
        for (size_t i = 0; i < p.size(); ++i) {
            const uint64_t c = mod.norm_u64(p[i].coeff);
            if (c == 0ULL) continue;
            if (wr > 0 && p[wr - 1].monom == p[i].monom) {
                p[wr - 1].coeff = mod.add_mod(p[wr - 1].coeff, c);
                if (p[wr - 1].coeff == 0ULL) --wr;
            } else {
                p[wr++] = Term{p[i].monom, c};
            }
        }
        p.resize(wr);
    }

    static uint64_t eval_prime_mod_dag(
        const std::vector<PolyRingNode>& nodes, uint32_t root_idx,
        const PreinvNmod64& mod, const std::vector<uint64_t>& env
    ) {
        std::vector<uint64_t> val(nodes.size(), 0ULL);
        for (size_t i = 0; i <= root_idx && i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == PolyOp::VAR) val[i] = (nd.lhs < env.size()) ? mod.norm_u64(env[nd.lhs]) : 0ULL;
            else if (nd.op == PolyOp::CONST) val[i] = mod.norm_u64(nd.imm_u64);
            else if (nd.op == PolyOp::NEG) val[i] = mod.neg_mod(val[nd.lhs]);
            else if (nd.op == PolyOp::ADD) val[i] = mod.add_mod(val[nd.lhs], val[nd.rhs]);
            else if (nd.op == PolyOp::SUB) val[i] = mod.sub_mod(val[nd.lhs], val[nd.rhs]);
            else if (nd.op == PolyOp::MUL) val[i] = mod.mul_mod(val[nd.lhs], val[nd.rhs]);
        }
        return (root_idx < val.size()) ? val[root_idx] : 0ULL;
    }

    static int64_t verify_prime_mod_polynomial_identity(
        const std::vector<PolyRingNode>& nodes, uint32_t lhs_idx, uint32_t rhs_idx,
        uint64_t prime_modulus, size_t max_terms = 4096, uint32_t max_degree = 64,
        uint64_t guard_mask = PackedMonom4Var64::kGuardMask, uint64_t corrupt_ninv_delta = 0
    ) {
        PreinvNmod64 mod{};
        if (!PreinvNmod64::init(prime_modulus, mod, corrupt_ninv_delta) ||
            nodes.empty() || lhs_idx >= nodes.size() || rhs_idx >= nodes.size()) {
            return -9710;
        }
        for (const auto& nd : nodes) {
            if (nd.op == PolyOp::VAR && nd.lhs >= 4u) return -9735;
        }
        std::vector<PackedPoly> memo(nodes.size());
        for (size_t i = 0; i < nodes.size(); ++i) {
            const auto& nd = nodes[i];
            if (nd.op == PolyOp::VAR) {
                PackedMonom4Var64 m{};
                if (!PackedMonom4Var64::from_var(nd.lhs, 1u, m)) return -9735;
                memo[i] = {{m.word, 1ULL % mod.n}};
            } else if (nd.op == PolyOp::CONST) {
                const uint64_t c = mod.norm_u64(nd.imm_u64);
                if (c != 0ULL) memo[i] = {{0ULL, c}};
            } else if (nd.op == PolyOp::NEG) {
                if (nd.lhs >= i) return -9710;
                memo[i] = memo[nd.lhs];
                for (auto& t : memo[i]) t.coeff = mod.neg_mod(t.coeff);
            } else if (nd.op == PolyOp::ADD || nd.op == PolyOp::SUB) {
                if (nd.lhs >= i || nd.rhs >= i) return -9710;
                memo[i] = memo[nd.lhs];
                memo[i].reserve(memo[nd.lhs].size() + memo[nd.rhs].size());
                for (const auto& t : memo[nd.rhs]) {
                    memo[i].push_back({t.monom, (nd.op == PolyOp::ADD) ? t.coeff : mod.neg_mod(t.coeff)});
                }
                canonicalize_in_place(memo[i], mod);
                if (memo[i].size() > max_terms) return -9735;
            } else if (nd.op == PolyOp::MUL) {
                if (nd.lhs >= i || nd.rhs >= i) return -9710;
                if (memo[nd.lhs].size() * memo[nd.rhs].size() > max_terms * 16u) return -9735;
                memo[i].reserve(memo[nd.lhs].size() * memo[nd.rhs].size());
                for (const auto& t1 : memo[nd.lhs]) {
                    for (const auto& t2 : memo[nd.rhs]) {
                        PackedMonom4Var64 pm{};
                        if (!PackedMonom4Var64::mul_checked({t1.monom}, {t2.monom}, pm, max_degree, guard_mask)) {
                            return -9735;
                        }
                        const uint64_t pc = mod.mul_mod(t1.coeff, t2.coeff);
                        if (pc != 0ULL) memo[i].push_back({pm.word, pc});
                    }
                }
                canonicalize_in_place(memo[i], mod);
                if (memo[i].size() > max_terms) return -9735;
            } else {
                return -9710;
            }
        }
        const auto& L = memo[lhs_idx];
        const auto& R = memo[rhs_idx];
        if (L.size() != R.size()) return -9710;
        for (size_t i = 0; i < L.size(); ++i) {
            if (L[i].monom != R[i].monom || L[i].coeff != R[i].coeff) return -9710;
        }
        return 1;
    }
};

} // namespace Aegis::Cert

#endif // AEGISCERT_PACKED_POLY_NMOD_TCB_HPP_INCLUDED
