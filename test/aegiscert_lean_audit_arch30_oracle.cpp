// @doc_ref: DOC-117 | @work_order: AL-DEV-1035
// ==============================================================================
// ARCH-30 ZERO-SHARED-CODE 7-MUTANT ORACLE FOR AEGISCERT LEAN 4 AXIOM & SPEC AUDIT
//   M-LEAN-1: Real CRLF `no,lean_name,axioms` CSV (quantum-topology schema) +
//             locked Statements.lean SHA-256 + bound DSSE Ed25519 -> PASS
//   M-LEAN-2: Injected `sorryAx` in axiom table -> FAIL CLOSED
//   M-LEAN-3: Injected `Lean.ofReduceBool` / custom axiom -> FAIL CLOSED
//   M-LEAN-4: 1-byte silent AI definition tamper in Statements.lean -> FAIL CLOSED
//             + `--forbid-sorry` ignores comments/strings but catches real `sorry`
//   M-LEAN-5: Tampered DSSE sig AND valid DSSE over unrelated file (replay) -> FAIL CLOSED
//   M-LEAN-6: Empty / header-only / malformed CSV -> FAIL CLOSED (no vacuous pass)
//   M-LEAN-7: `dsse-verify --envelope <file> --pubkey <keyfile>` CLI parity
//
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================

#include <fcntl.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

namespace {

struct CliRes {
    int code = -1;
    std::string out;
};

CliRes run_cli(const std::vector<std::string>& argv) {
    CliRes r{};
    int p[2]{-1, -1};
    if (::pipe(p) != 0) return r;
    const pid_t pid = ::fork();
    if (pid == 0) {
        ::dup2(p[1], STDOUT_FILENO);
        ::dup2(p[1], STDERR_FILENO);
        ::close(p[0]);
        ::close(p[1]);
        std::vector<char*> ca;
        for (const auto& s : argv) ca.push_back(const_cast<char*>(s.c_str()));
        ca.push_back(nullptr);
        ::execvp(ca[0], ca.data());
        ::_exit(127);
    }
    ::close(p[1]);
    char buf[4096];
    ssize_t n = 0;
    while ((n = ::read(p[0], buf, sizeof(buf))) > 0) r.out.append(buf, static_cast<size_t>(n));
    ::close(p[0]);
    int st = 0;
    ::waitpid(pid, &st, 0);
    r.code = WIFEXITED(st) ? WEXITSTATUS(st) : 128;
    return r;
}

void must(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "[ARCH-30 LEAN-AUDIT FAIL] " << msg << "\n";
        std::exit(1);
    }
}

void write_file(const std::filesystem::path& p, const std::string& content) {
    std::ofstream ofs(p, std::ios::binary | std::ios::trunc);
    ofs.write(content.data(), static_cast<std::streamsize>(content.size()));
    must(ofs.good(), "Failed writing " + p.string());
}

std::string extract_json_string(const std::string& json, const std::string& key) {
    const std::string pat = "\"" + key + "\":\"";
    const size_t pos = json.find(pat);
    if (pos == std::string::npos) return "";
    const size_t start = pos + pat.size();
    const size_t end = json.find('"', start);
    if (end == std::string::npos) return "";
    return json.substr(start, end - start);
}

} // namespace

int main(int argc, char** argv) {
    const std::string bin = (argc >= 2) ? argv[1] : "./bin/aegiscert";
    namespace fs = std::filesystem;
    const fs::path wdir = fs::temp_directory_path() / ("aegiscert_lean_oracle_" + std::to_string(::getpid()));
    std::error_code ec;
    fs::create_directories(wdir, ec);

    // Exact CRLF + quoted schema matching formal-math-library/quantum-topology/pinnacles/axioms.csv
    const fs::path clean_csv = wdir / "axioms_clean.csv";
    write_file(
        clean_csv,
        "no,lean_name,axioms\r\n"
        "1,Braid.BraidGroup.dehornoy_word_problem_proved,\"propext, Classical.choice, Quot.sound\"\r\n"
        "2,Braid.BraidGroup.sigma_trichotomy_proved,\"propext, Classical.choice, Quot.sound\"\r\n"
        "3,PureConstructive.identity_lemma,\"\"\r\n"
    );

    const fs::path stmt_locked = wdir / "Statements.lean";
    write_file(
        stmt_locked,
        "-- Locked specification file (sorry in comments must be ignored)\n"
        "/- nested /- sorry -/ block comment -/\n"
        "def tag : String := \"sorry\"\n"
        "theorem dehornoy_word_problem : True := by trivial\n"
    );

    const fs::path stmt_with_sorry = wdir / "StatementsSorry.lean";
    write_file(
        stmt_with_sorry,
        "-- Locked spec with real unproved sorry\n"
        "theorem unfinished : False := by\n"
        "  sorry\n"
    );

    // Step 0: Run clean audit to capture canonical SHA-256 digests
    const auto base = run_cli({bin, "verify-lean-audit", "--axioms-csv", clean_csv.string(), "--statement-file", stmt_locked.string(), "--forbid-sorry", "--json"});
    must(base.code == 0 && base.out.find("\"ok\":true") != std::string::npos && base.out.find("\"rowsChecked\":3") != std::string::npos,
         "Baseline clean audit failed: " + base.out);
    const std::string csv_sha = extract_json_string(base.out, "axiomsCsvSha256");
    const std::string stmt_sha = extract_json_string(base.out, "statementSha256");
    must(csv_sha.size() == 64u && stmt_sha.size() == 64u, "Missing SHA-256 digests in output: " + base.out);

    // Sign a DSSE manifest binding BOTH csv_sha and stmt_sha
    const fs::path manifest_json = wdir / "audit_manifest.json";
    write_file(
        manifest_json,
        "{\"axiomsCsvSha256\":\"" + csv_sha + "\",\"statementSha256\":\"" + stmt_sha + "\"}\n"
    );
    const fs::path dsse_path = wdir / "audit.dsse.json";
    const auto sign_res = run_cli({
        bin, "dsse-sign", "--payload", manifest_json.string(),
        "--payload-type", "application/vnd.aventine.lean-audit+json",
        "--demo-seed", "--out", dsse_path.string()
    });
    must(sign_res.code == 0 && sign_res.out.find("\"ok\":true") != std::string::npos, "dsse-sign failed: " + sign_res.out);
    const std::string pub_hex = extract_json_string(sign_res.out, "signerPubkeyHex");
    must(pub_hex.size() == 64u, "Missing signerPubkeyHex: " + sign_res.out);
    const fs::path pub_file = wdir / "reviewer.pub";
    write_file(pub_file, pub_hex + "\n");

    // M-LEAN-1: Full bound audit (CRLF CSV + locked statement SHA + --forbid-sorry + DSSE Ed25519) PASSES
    const auto m1 = run_cli({
        bin, "verify-lean-audit",
        "--axioms-csv", clean_csv.string(),
        "--statement-file", stmt_locked.string(),
        "--expected-sha256", stmt_sha,
        "--forbid-sorry",
        "--dsse", dsse_path.string(),
        "--pubkey", pub_file.string(),
        "--expected-payload-type", "application/vnd.aventine.lean-audit+json",
        "--json"
    });
    must(m1.code == 0 && m1.out.find("\"ok\":true") != std::string::npos &&
         m1.out.find("\"statementShaMatch\":true") != std::string::npos &&
         m1.out.find("\"dsseArtifactBound\":true") != std::string::npos,
         "M-LEAN-1 failed: " + m1.out);

    // M-LEAN-2: Injected sorryAx MUST fail closed
    const fs::path csv_sorry = wdir / "axioms_sorry.csv";
    write_file(
        csv_sorry,
        "no,lean_name,axioms\r\n"
        "1,Braid.good_thm,\"propext, Classical.choice\"\r\n"
        "2,Braid.cheated_thm,\"propext, sorryAx, Quot.sound\"\r\n"
    );
    const auto m2 = run_cli({bin, "verify-lean-audit", "--axioms-csv", csv_sorry.string(), "--json"});
    must(m2.code != 0 && m2.out.find("\"ok\":false") != std::string::npos &&
         m2.out.find("sorryAx") != std::string::npos && m2.out.find("Braid.cheated_thm") != std::string::npos,
         "M-LEAN-2 failed to catch sorryAx: " + m2.out);

    // M-LEAN-3: Injected Lean.ofReduceBool (native_decide) & custom axiom MUST fail closed
    const fs::path csv_native = wdir / "axioms_native_decide.csv";
    write_file(
        csv_native,
        "lean_name,axioms\n"
        "FastCheck.native_thm,\"propext, Lean.ofReduceBool\"\n"
    );
    const auto m3a = run_cli({bin, "verify-lean-audit", "--axioms-csv", csv_native.string(), "--json"});
    must(m3a.code != 0 && m3a.out.find("\"ok\":false") != std::string::npos &&
         m3a.out.find("Lean.ofReduceBool") != std::string::npos,
         "M-LEAN-3a failed to catch Lean.ofReduceBool: " + m3a.out);

    // Strict --zero-axioms rejects Classical.choice
    const auto m3b = run_cli({bin, "verify-lean-audit", "--axioms-csv", clean_csv.string(), "--zero-axioms", "--json"});
    must(m3b.code != 0 && m3b.out.find("\"ok\":false") != std::string::npos &&
         m3b.out.find("Classical.choice") != std::string::npos,
         "M-LEAN-3b --zero-axioms failed to reject Classical.choice: " + m3b.out);

    // M-LEAN-4: 1-byte silent AI definition tamper in Statements.lean MUST fail closed + --forbid-sorry catches real sorry
    const fs::path stmt_tampered = wdir / "StatementsTampered.lean";
    write_file(
        stmt_tampered,
        "-- Locked specification file (sorry in comments must be ignored)\n"
        "/- nested /- sorry -/ block comment -/\n"
        "def tag : String := \"sorry\"\n"
        "theorem dehornoy_word_problem : True := by trivial \n" // +1 trailing space
    );
    const auto m4a = run_cli({
        bin, "verify-lean-audit",
        "--axioms-csv", clean_csv.string(),
        "--statement-file", stmt_tampered.string(),
        "--expected-sha256", stmt_sha,
        "--json"
    });
    must(m4a.code != 0 && m4a.out.find("\"ok\":false") != std::string::npos &&
         m4a.out.find("REJECTED_LOCKED_STATEMENT_DRIFT") != std::string::npos,
         "M-LEAN-4a failed to catch 1-byte spec drift: " + m4a.out);

    const auto m4b = run_cli({
        bin, "verify-lean-audit",
        "--axioms-csv", clean_csv.string(),
        "--statement-file", stmt_with_sorry.string(),
        "--forbid-sorry",
        "--json"
    });
    must(m4b.code != 0 && m4b.out.find("\"ok\":false") != std::string::npos &&
         m4b.out.find("\"sorryFoundLine\":3") != std::string::npos,
         "M-LEAN-4b failed to catch real sorry at line 3: " + m4b.out);

    // M-LEAN-5a: Forged DSSE signature rejected
    std::ifstream ifs(dsse_path, std::ios::binary);
    std::string dsse_tampered((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
    ifs.close();
    const size_t sig_pos = dsse_tampered.find("\"sig\": \"");
    must(sig_pos != std::string::npos, "Could not locate sig in DSSE JSON");
    dsse_tampered[sig_pos + 10u] = (dsse_tampered[sig_pos + 10u] == 'A') ? 'B' : 'A';
    const fs::path dsse_forged = wdir / "audit_forged.dsse.json";
    write_file(dsse_forged, dsse_tampered);
    const auto m5a = run_cli({
        bin, "verify-lean-audit",
        "--axioms-csv", clean_csv.string(),
        "--statement-file", stmt_locked.string(),
        "--dsse", dsse_forged.string(),
        "--pubkey", pub_hex,
        "--json"
    });
    must(m5a.code != 0 && m5a.out.find("\"ok\":false") != std::string::npos,
         "M-LEAN-5a failed to reject tampered DSSE sig: " + m5a.out);

    // M-LEAN-5b: Cryptographically VALID DSSE signature over an UNRELATED payload (cross-file replay) MUST fail closed!
    const fs::path unrelated_payload = wdir / "unrelated.json";
    write_file(unrelated_payload, "{\"note\":\"valid signature over wrong file\"}\n");
    const fs::path dsse_unrelated = wdir / "unrelated.dsse.json";
    const auto sign_unrel = run_cli({bin, "dsse-sign", "--payload", unrelated_payload.string(), "--demo-seed", "--out", dsse_unrelated.string()});
    must(sign_unrel.code == 0, "sign unrelated failed");
    const auto m5b = run_cli({
        bin, "verify-lean-audit",
        "--axioms-csv", clean_csv.string(),
        "--statement-file", stmt_locked.string(),
        "--dsse", dsse_unrelated.string(),
        "--pubkey", pub_hex,
        "--json"
    });
    must(m5b.code != 0 && m5b.out.find("\"ok\":false") != std::string::npos &&
         m5b.out.find("\"dsseSignatureValid\":true") != std::string::npos &&
         m5b.out.find("\"dsseArtifactBound\":false") != std::string::npos,
         "M-LEAN-5b failed to reject cross-file DSSE replay: " + m5b.out);

    // M-LEAN-6: Empty / header-only CSV fails closed (never vacuously passes on 0 rows)
    const fs::path csv_empty = wdir / "axioms_empty.csv";
    write_file(csv_empty, "no,lean_name,axioms\r\n");
    const auto m6 = run_cli({bin, "verify-lean-audit", "--axioms-csv", csv_empty.string(), "--json"});
    must(m6.code != 0 && m6.out.find("\"ok\":false") != std::string::npos,
         "M-LEAN-6 header-only CSV must fail closed: " + m6.out);

    // M-LEAN-7: dsse-verify --envelope <file> --pubkey <keyfile> parity check
    const auto m7 = run_cli({bin, "dsse-verify", "--envelope", dsse_path.string(), "--pubkey", pub_file.string(), "--json"});
    must(m7.code == 0 && m7.out.find("\"ok\":true") != std::string::npos,
         "M-LEAN-7 dsse-verify --envelope + keyfile failed: " + m7.out);

    fs::remove_all(wdir, ec);
    std::cout << "[PASS] aegiscert_lean_audit_arch30_oracle: 7/7 fail-closed mutants (M-LEAN-1..7) verified.\n";
    return 0;
}
