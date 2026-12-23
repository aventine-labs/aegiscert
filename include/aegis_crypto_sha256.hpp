// @doc_ref: DOC-103 (docs/living_apps/DOC_103_aegis_core.md) | @work_order: AL-DEV-218A
// ==============================================================================
// AEGIS CORE: CANONICAL DEPENDENCY-FREE FIPS 180-4 SHA-256 ENGINE
// File: packages/aegis-core/include/aegis_crypto_sha256.hpp
//
// Consolidates the 5 duplicated hand-rolled SHA-256 implementations across
// acvs_native_engine.cpp, aldb_native_engine.cpp, and aegis-specula into one
// audited, zero-dependency C++20 implementation.
//
// Strict Rule 6: Zero em-dashes and zero en-dashes across all source and comments.
// ==============================================================================

#ifndef AEGIS_CORE_CRYPTO_SHA256_HPP
#define AEGIS_CORE_CRYPTO_SHA256_HPP

#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>
#include <string_view>
#include <vector>

namespace aegis::crypto {

inline void sha256_bytes(const uint8_t* data, size_t len, uint8_t out32[32]) noexcept {
    static constexpr uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    auto rotr = [](uint32_t x, uint32_t n) noexcept -> uint32_t {
        return (x >> n) | (x << (32u - n));
    };

    uint32_t H[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    const uint64_t bitLen = static_cast<uint64_t>(len) * 8ULL;
    const size_t rem = (len + 9u) % 64u;
    const size_t padZeroes = (rem == 0u) ? 0u : (64u - rem);
    const size_t totalLen = len + 1u + padZeroes + 8u;

    std::vector<uint8_t> msg(totalLen, 0u);
    if (len > 0 && data != nullptr) {
        std::memcpy(msg.data(), data, len);
    }
    msg[len] = 0x80u;
    for (int i = 0; i < 8; ++i) {
        msg[totalLen - 1u - static_cast<size_t>(i)] = static_cast<uint8_t>((bitLen >> (i * 8)) & 0xFFu);
    }

    for (size_t offset = 0; offset < totalLen; offset += 64u) {
        uint32_t W[64];
        for (int t = 0; t < 16; ++t) {
            const size_t idx = offset + static_cast<size_t>(t) * 4u;
            W[t] = (static_cast<uint32_t>(msg[idx]) << 24) |
                   (static_cast<uint32_t>(msg[idx + 1]) << 16) |
                   (static_cast<uint32_t>(msg[idx + 2]) << 8) |
                   static_cast<uint32_t>(msg[idx + 3]);
        }
        for (int t = 16; t < 64; ++t) {
            const uint32_t s0 = rotr(W[t - 15], 7u) ^ rotr(W[t - 15], 18u) ^ (W[t - 15] >> 3);
            const uint32_t s1 = rotr(W[t - 2], 17u) ^ rotr(W[t - 2], 19u) ^ (W[t - 2] >> 10);
            W[t] = W[t - 16] + s0 + W[t - 7] + s1;
        }
        uint32_t a = H[0], b = H[1], c = H[2], d = H[3];
        uint32_t e = H[4], f = H[5], g = H[6], h = H[7];
        for (int t = 0; t < 64; ++t) {
            const uint32_t S1 = rotr(e, 6u) ^ rotr(e, 11u) ^ rotr(e, 25u);
            const uint32_t ch = (e & f) ^ ((~e) & g);
            const uint32_t temp1 = h + S1 + ch + K[t] + W[t];
            const uint32_t S0 = rotr(a, 2u) ^ rotr(a, 13u) ^ rotr(a, 22u);
            const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            const uint32_t temp2 = S0 + maj;
            h = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        H[0] += a; H[1] += b; H[2] += c; H[3] += d;
        H[4] += e; H[5] += f; H[6] += g; H[7] += h;
    }

    for (int i = 0; i < 8; ++i) {
        out32[i * 4 + 0] = static_cast<uint8_t>((H[i] >> 24) & 0xFFu);
        out32[i * 4 + 1] = static_cast<uint8_t>((H[i] >> 16) & 0xFFu);
        out32[i * 4 + 2] = static_cast<uint8_t>((H[i] >> 8) & 0xFFu);
        out32[i * 4 + 3] = static_cast<uint8_t>(H[i] & 0xFFu);
    }
}

inline std::string sha256_hex(const uint8_t* data, size_t len) {
    uint8_t digest[32];
    sha256_bytes(data, len, digest);
    static constexpr char kHex[] = "0123456789abcdef";
    std::string out(64, '0');
    for (size_t i = 0; i < 32; ++i) {
        out[i * 2]     = kHex[(digest[i] >> 4) & 0x0Fu];
        out[i * 2 + 1] = kHex[digest[i] & 0x0Fu];
    }
    return out;
}

inline std::string sha256_str_hex(std::string_view s) {
    return sha256_hex(reinterpret_cast<const uint8_t*>(s.data()), s.size());
}

inline void sha256_lo_hi64(const uint8_t* data, size_t len, uint64_t& outLo64, uint64_t& outHi64) noexcept {
    uint8_t digest[32];
    sha256_bytes(data, len, digest);
    outLo64 = 0;
    outHi64 = 0;
    for (int i = 0; i < 8; ++i) {
        outLo64 = (outLo64 << 8) | static_cast<uint64_t>(digest[i]);
        outHi64 = (outHi64 << 8) | static_cast<uint64_t>(digest[8 + i]);
    }
}

} // namespace aegis::crypto

#endif // AEGIS_CORE_CRYPTO_SHA256_HPP
