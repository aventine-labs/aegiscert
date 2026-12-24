// @doc_ref: DOC-117 | @work_order: AL-DEV-1040 (AL-CAP-0206)
// ==============================================================================
// INDEPENDENT ARCH-30 6-MUTANT ORACLE FOR AEGISCERT v1.2.0 DEFINITION-FIDELITY
// Zero shared code: spawns `./bin/aegiscert` as a black-box binary and hashes
// independently via OpenSSL EVP_sha256.
//
// Mutants verified:
//   M-ACSPEC-1: Clean locked .aeg.spec + matching impl.aeg + pinned SHA-256 -> PASS
//   M-ACSPEC-2: 1-byte tamper in locked .aeg.spec -> FAIL CLOSED (-9731)
//   M-ACSPEC-3: Weakened tautological @ensures(result == result) -> FAIL CLOSED (-9721)
//   M-ACSPEC-4: Dropped @secret taint qualifier -> FAIL CLOSED (-9731)
//   M-ACSPEC-5: `spec-readback` deterministic plain-English + exact SHA-256 + axiom ledger
//   M-ACSPEC-6: `passport --spec` embeds readback on clean match & FAILS CLOSED
//               (WITHDRAWN_LOCKED_SPEC_DRIFT) on spec/source drift
//
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================

#include <openssl/evp.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>

namespace {

struct CmdOut {
    int exit_code = -1;
    std::string stdout_text;
};

std::string independent_sha256_hex(const std::string& data) {
    unsigned char digest[EVP_MAX_MD_SIZE];
    unsigned int dlen = 0;
    EVP_MD_CTX* ctx = EVP_MD_CTX_new();
    if (!ctx) return "";
    EVP_DigestInit_ex(ctx, EVP_sha256(), nullptr);
    EVP_DigestUpdate(ctx, data.data(), data.size());
    EVP_DigestFinal_ex(ctx, digest, &dlen);
    EVP_MD_CTX_free(ctx);
    static constexpr char kHex[] = "0123456789abcdef";
    std::string out;
    out.reserve(dlen * 2u);
    for (unsigned int i = 0; i < dlen; ++i) {
        out.push_back(kHex[(digest[i] >> 4u) & 0x0Fu]);
        out.push_back(kHex[digest[i] & 0x0Fu]);
    }
    return out;
}

CmdOut run_cmd(const std::string& cmd) {
    CmdOut res{};
    FILE* fp = popen((cmd + " 2>&1").c_str(), "r");
    if (!fp) return res;
    char buf[4096];
    while (std::fgets(buf, sizeof(buf), fp) != nullptr) res.stdout_text.append(buf);
    const int st = pclose(fp);
    res.exit_code = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    return res;
}

void write_text(const std::filesystem::path& p, const std::string& s) {
    std::ofstream ofs(p, std::ios::binary);
    ofs << s;
}

bool expect(bool cond, const std::string& msg, const std::string& out = "") {
    if (!cond) {
        std::cerr << "[FAIL] " << msg;
        if (!out.empty()) std::cerr << "\n  output: " << out;
        std::cerr << "\n";
        return false;
    }
    return true;
}

} // namespace

int main(int argc, char** argv) {
    const std::string bin = (argc > 1) ? argv[1] : "./bin/aegiscert";
    const std::filesystem::path tmp =
        std::filesystem::temp_directory_path() /
        ("aegiscert_spec_oracle_" + std::to_string(static_cast<long>(getpid())));
    std::error_code ec;
    std::filesystem::remove_all(tmp, ec);
    std::filesystem::create_directories(tmp, ec);

    const std::string spec_src =
        "module cert_spec_oracle;\n"
        "@pure\n"
        "@no_heap\n"
        "@deterministic\n"
        "@requires(x >= 0 && x <= 1000)\n"
        "@ensures(result >= x && result <= x + 10)\n"
        "@verify(add_bounded(5, 9) == 15)\n"
        "export fn add_bounded(x: i64, @secret key_tag: i64) -> i64;\n";

    const std::string impl_src =
        "module cert_spec_oracle;\n"
        "@pure\n"
        "@no_heap\n"
        "@deterministic\n"
        "@requires(x >= 0 && x <= 1000)\n"
        "@ensures(result >= x && result <= x + 10)\n"
        "@verify(add_bounded(5, 9) == 15)\n"
        "export fn add_bounded(x: i64, @secret key_tag: i64) -> i64 {\n"
        "    let _k: i64 = key_tag;\n"
        "    return x + 10;\n"
        "}\n";

    const auto spec_p = tmp / "locked.aeg.spec";
    const auto impl_p = tmp / "impl.aeg";
    write_text(spec_p, spec_src);
    write_text(impl_p, impl_src);
    const std::string spec_sha = independent_sha256_hex(spec_src);

    bool ok = true;

    // M-ACSPEC-1: Clean locked spec match + pinned SHA-256
    {
        const auto r = run_cmd(
            bin + " check-locked-spec --spec " + spec_p.string() +
            " --impl " + impl_p.string() +
            " --expected-spec-sha256 " + spec_sha + " --json"
        );
        const bool pass =
            expect(r.exit_code == 0, "M-ACSPEC-1 exit == 0", r.stdout_text) &&
            expect(r.stdout_text.find("\"ok\":true") != std::string::npos, "M-ACSPEC-1 ok:true", r.stdout_text) &&
            expect(r.stdout_text.find("\"verdict\":1") != std::string::npos, "M-ACSPEC-1 verdict:1", r.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-1: Clean locked .aeg.spec + pinned SHA-256 passed\n";
    }

    // M-ACSPEC-2: 1-byte tamper on locked spec
    {
        const auto bad_spec = tmp / "tampered.aeg.spec";
        write_text(bad_spec, spec_src + "\n");
        const auto r = run_cmd(
            bin + " check-locked-spec --spec " + bad_spec.string() +
            " --impl " + impl_p.string() +
            " --expected-spec-sha256 " + spec_sha + " --json"
        );
        const bool pass =
            expect(r.exit_code != 0, "M-ACSPEC-2 exit != 0", r.stdout_text) &&
            expect(r.stdout_text.find("\"verdict\":-9731") != std::string::npos, "M-ACSPEC-2 verdict:-9731", r.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-2: 1-byte locked spec tamper failed closed (-9731)\n";
    }

    // M-ACSPEC-3: Tautological @ensures(result == result)
    {
        const std::string taut_impl =
            "module cert_spec_oracle;\n"
            "@requires(x >= 0 && x <= 1000)\n"
            "@ensures(result == result)\n"
            "export fn add_bounded(x: i64, @secret key_tag: i64) -> i64 { return 0; }\n";
        const auto p = tmp / "taut_impl.aeg";
        write_text(p, taut_impl);
        const auto r = run_cmd(
            bin + " check-locked-spec --spec " + spec_p.string() + " --impl " + p.string() + " --json"
        );
        const bool pass =
            expect(r.exit_code != 0, "M-ACSPEC-3 exit != 0", r.stdout_text) &&
            expect(r.stdout_text.find("\"verdict\":-9721") != std::string::npos, "M-ACSPEC-3 verdict:-9721", r.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-3: Tautological @ensures failed closed (-9721)\n";
    }

    // M-ACSPEC-4: Dropped @secret taint qualifier
    {
        const std::string nosec_impl =
            "module cert_spec_oracle;\n"
            "@requires(x >= 0 && x <= 1000)\n"
            "@ensures(result >= x && result <= x + 10)\n"
            "export fn add_bounded(x: i64, key_tag: i64) -> i64 { return x + 10; }\n";
        const auto p = tmp / "nosec_impl.aeg";
        write_text(p, nosec_impl);
        const auto r = run_cmd(
            bin + " check-locked-spec --spec " + spec_p.string() + " --impl " + p.string() + " --json"
        );
        const bool pass =
            expect(r.exit_code != 0, "M-ACSPEC-4 exit != 0", r.stdout_text) &&
            expect(r.stdout_text.find("\"taintMatch\":false") != std::string::npos, "M-ACSPEC-4 taintMatch:false", r.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-4: Dropped @secret taint failed closed\n";
    }

    // M-ACSPEC-5: Deterministic plain-English spec-readback + exact SHA-256 + axiom ledger
    {
        const std::string impl_sha = independent_sha256_hex(impl_src);
        const auto r = run_cmd(bin + " spec-readback " + impl_p.string() + " --json");
        const bool pass =
            expect(r.exit_code == 0, "M-ACSPEC-5 exit == 0", r.stdout_text) &&
            expect(r.stdout_text.find("\"fileSha256\":\"" + impl_sha + "\"") != std::string::npos, "M-ACSPEC-5 exact sha256", r.stdout_text) &&
            expect(r.stdout_text.find("is at least") != std::string::npos, "M-ACSPEC-5 plain-English phrase", r.stdout_text) &&
            expect(r.stdout_text.find("\"secretParams\":[\"key_tag\"]") != std::string::npos, "M-ACSPEC-5 secret param", r.stdout_text) &&
            expect(r.stdout_text.find("DEFINITION_FIDELITY_BOUNDARY") != std::string::npos, "M-ACSPEC-5 axiom ledger", r.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-5: Deterministic plain-English spec-readback + axiom ledger verified\n";
    }

    // M-ACSPEC-6: Passport --spec integration (valid embedded readback + fail-closed on spec drift)
    {
        const auto acert_p = tmp / "demo.acert";
        const auto pack_r = run_cmd(bin + " pack-demo " + acert_p.string());
        const auto demo_src_p = tmp / "demo_src.aeg";
        write_text(demo_src_p, "transaction_engine_v1");
        const auto p_ok = run_cmd(
            bin + " passport " + acert_p.string() +
            " --spec " + spec_p.string() +
            " --expected-spec-sha256 " + spec_sha
        );
        const auto p_drift = run_cmd(
            bin + " passport " + acert_p.string() +
            " --against-source " + demo_src_p.string() +
            " --spec " + spec_p.string()
        );
        const bool pass =
            expect(pack_r.exit_code == 0, "M-ACSPEC-6 pack-demo ok", pack_r.stdout_text) &&
            expect(p_ok.exit_code == 0, "M-ACSPEC-6 passport --spec exit == 0", p_ok.stdout_text) &&
            expect(p_ok.stdout_text.find("\"lockedSpecVerified\":true") != std::string::npos, "M-ACSPEC-6 lockedSpecVerified:true", p_ok.stdout_text) &&
            expect(p_ok.stdout_text.find("\"lockedSpecReadback\"") != std::string::npos, "M-ACSPEC-6 readback embedded", p_ok.stdout_text) &&
            expect(p_drift.exit_code != 0, "M-ACSPEC-6 passport drift exit != 0", p_drift.stdout_text) &&
            expect(p_drift.stdout_text.find("WITHDRAWN_LOCKED_SPEC_DRIFT") != std::string::npos, "M-ACSPEC-6 WITHDRAWN_LOCKED_SPEC_DRIFT", p_drift.stdout_text);
        ok = ok && pass;
        if (pass) std::cout << "[PASS] M-ACSPEC-6: Assurance Passport --spec embedding and drift fail-closed verified\n";
    }

    std::filesystem::remove_all(tmp, ec);
    if (!ok) {
        std::cerr << "AEGISCERT v1.2.0 DEFINITION-FIDELITY ORACLE FAILED.\n";
        return 1;
    }
    std::cout << "ALL 6/6 AEGISCERT v1.2.0 DEFINITION-FIDELITY MUTANTS PASSED.\n";
    return 0;
}
