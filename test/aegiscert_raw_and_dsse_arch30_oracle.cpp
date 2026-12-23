// @doc_ref: DOC-117 | @work_order: AL-DEV-943
// ==============================================================================
// ZERO-SHARED-CODE ARCH-30 FALSIFICATION ORACLE FOR AEGISCERT PHASE 1A
// Verifies:
//   M-CERT-01: Raw DIMACS CNF + ASCII LRAT refutation (`verify-raw --cnf --lrat`)
//              passes valid proof and rejects forged hint chain (-9710).
//   M-CERT-02: Raw VIPR 1.0 MILP infeasibility certificate (`verify-raw --vipr`)
//              with Chvatal-Gomory `rnd` + `lin` passes valid proof and rejects
//              fractional rounding fraud (-9710).
//   M-CERT-03: Raw Metamath `.mm` database (`verify-raw --mm`) passes valid
//              theorem and rejects $d disjoint-variable violation (-9710).
//   M-CERT-04: Standard in-toto DSSE v1.0 (`dsse-sign` / `dsse-verify`) verifies
//              exact PAE + Ed25519 signature, rejects 1-byte tampered payload,
//              rejects PAE payloadType-confusion swap, and rejects wrong pubkey.
// Strict Rule 6: Zero em-dashes and zero en-dashes.
// ==============================================================================

#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>

namespace fs = std::filesystem;

namespace {

struct CmdRes {
    int rc = -1;
    std::string out;
};

CmdRes runCmd(const std::string& cmd) {
    CmdRes r;
    FILE* p = ::popen((cmd + " 2>&1").c_str(), "r");
    assert(p != nullptr);
    char buf[4096];
    while (size_t n = std::fread(buf, 1, sizeof(buf), p)) r.out.append(buf, n);
    int st = ::pclose(p);
    r.rc = WIFEXITED(st) ? WEXITSTATUS(st) : -1;
    return r;
}

void writeFile(const fs::path& p, const std::string& s) {
    std::ofstream f(p, std::ios::binary | std::ios::trunc);
    assert(f.good());
    f.write(s.data(), static_cast<std::streamsize>(s.size()));
    assert(f.good());
}

std::string readFile(const fs::path& p) {
    std::ifstream f(p, std::ios::binary);
    return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

std::string extractJsonStr(const std::string& json, const std::string& key) {
    const std::string pat = "\"" + key + "\":\"";
    const size_t pos = json.find(pat);
    if (pos == std::string::npos) return "";
    const size_t start = pos + pat.size();
    const size_t end = json.find('"', start);
    if (end == std::string::npos) return "";
    return json.substr(start, end - start);
}

#define MUST(cond, msg) do { \
    if (!(cond)) { std::cerr << "[FAIL] " << (msg) << " (line " << __LINE__ << ")\n"; return 1; } \
} while (0)

} // namespace

int main(int argc, char** argv) {
    MUST(argc >= 2, "Usage: aegiscert_raw_and_dsse_arch30_oracle <bin/aegiscert>");
    const std::string bin = argv[1];
    const fs::path tmp = fs::path("/tmp") / ("acert_raw_dsse_" + std::to_string(::getpid()));
    fs::remove_all(tmp);
    fs::create_directories(tmp);

    // ------------------------------------------------------------------
    // M-CERT-01: Raw DIMACS CNF + LRAT
    // ------------------------------------------------------------------
    const fs::path cnf = tmp / "unsat.cnf";
    const fs::path lratOk = tmp / "ok.lrat";
    const fs::path lratBad = tmp / "forged.lrat";
    writeFile(cnf, "p cnf 1 2\n1 0\n-1 0\n");
    writeFile(lratOk, "3 0 1 2 0\n");
    writeFile(lratBad, "3 0 1 0\n");

    const CmdRes rLratOk = runCmd(bin + " verify-raw --cnf " + cnf.string() + " --lrat " + lratOk.string() + " --json");
    MUST(rLratOk.rc == 0 && rLratOk.out.find("\"ok\":true") != std::string::npos, "Raw valid LRAT failed: " + rLratOk.out);

    const CmdRes rLratBad = runCmd(bin + " verify-raw --cnf " + cnf.string() + " --lrat " + lratBad.string() + " --json");
    MUST(rLratBad.rc != 0 && rLratBad.out.find("\"verdict\":-9710") != std::string::npos, "Forged LRAT not rejected: " + rLratBad.out);

    // ------------------------------------------------------------------
    // M-CERT-02: Raw VIPR 1.0 MILP infeasibility (2*x <= 1, 2*x >= 1, x in Z)
    //   c0: 2 x <= 1  -> rnd(1/2 * c0): x <= floor(1/2) = 0
    //   c1: 2 x >= 1  -> rnd(1/2 * c1): x >= ceil(1/2)  = 1
    //   lin: 1*c3 (x >= 1) + (-1)*c2 (-x >= 0) => 0 >= 1 (absurd!)
    // ------------------------------------------------------------------
    const fs::path viprOk = tmp / "cg_infeas.vipr";
    const fs::path viprBad = tmp / "cg_fraud.vipr";
    writeFile(viprOk,
        "VER 1.0\n"
        "VAR 1\n"
        "x0\n"
        "INT 1\n"
        "0\n"
        "OBJ min\n"
        "0\n"
        "CON 2 0\n"
        "c0 L 1 1 0 2\n"
        "c1 G 1 1 0 2\n"
        "RTP infeas\n"
        "SOL 0\n"
        "DER 3\n"
        "d0 L 0 1 0 1 { rnd 1 0 1/2 } -1\n"
        "d1 G 1 1 0 1 { rnd 1 1 1/2 } -1\n"
        "d2 G 1 0 { lin 2 3 1 2 -1 } -1\n");
    // Fraud mutant: tries to claim x <= 0 from continuous (INT 0) variable!
    writeFile(viprBad,
        "VER 1.0\n"
        "VAR 1\n"
        "x0\n"
        "INT 0\n"
        "OBJ min\n"
        "0\n"
        "CON 2 0\n"
        "c0 L 1 1 0 2\n"
        "c1 G 1 1 0 2\n"
        "RTP infeas\n"
        "SOL 0\n"
        "DER 3\n"
        "d0 L 0 1 0 1 { rnd 1 0 1/2 } -1\n"
        "d1 G 1 1 0 1 { rnd 1 1 1/2 } -1\n"
        "d2 G 1 0 { lin 2 3 1 2 -1 } -1\n");

    const CmdRes rViprOk = runCmd(bin + " verify-raw --vipr " + viprOk.string() + " --json");
    MUST(rViprOk.rc == 0 && rViprOk.out.find("\"ok\":true") != std::string::npos, "Raw valid VIPR failed: " + rViprOk.out);

    const CmdRes rViprBad = runCmd(bin + " verify-raw --vipr " + viprBad.string() + " --json");
    MUST(rViprBad.rc != 0 && rViprBad.out.find("\"verdict\":-9710") != std::string::npos, "Fraudulent VIPR rnd on continuous var not rejected: " + rViprBad.out);

    // ------------------------------------------------------------------
    // M-CERT-03: Raw Metamath .mm
    // ------------------------------------------------------------------
    const fs::path mmOk = tmp / "ok.mm";
    const fs::path mmBad = tmp / "bad_disj.mm";
    writeFile(mmOk,
        "$c wff |- A. = $.\n$v x y $.\nvx $f wff x $. vy $f wff y $.\n"
        "${ $d x y $. ax-d $a |- A. x y = y $. $}\n"
        "$d x y $.\n"
        "thm1 $p |- A. x y = y $= vx vy ax-d $.\n");
    writeFile(mmBad,
        "$c wff |- A. = $.\n$v x y $.\nvx $f wff x $. vy $f wff y $.\n"
        "${ $d x y $. ax-d $a |- A. x y = y $. $}\n"
        "thm1 $p |- A. x x = x $= vx vx ax-d $.\n");

    const CmdRes rMmOk = runCmd(bin + " verify-raw --mm " + mmOk.string() + " --theorem thm1 --json");
    MUST(rMmOk.rc == 0 && rMmOk.out.find("\"ok\":true") != std::string::npos, "Raw valid Metamath failed: " + rMmOk.out);

    const CmdRes rMmBad = runCmd(bin + " verify-raw --mm " + mmBad.string() + " --theorem thm1 --json");
    MUST(rMmBad.rc != 0 && rMmBad.out.find("\"verdict\":-9710") != std::string::npos, "Invalid Metamath $d violation not rejected: " + rMmBad.out);

    // ------------------------------------------------------------------
    // M-CERT-04: Standard in-toto DSSE v1.0 PAE + Ed25519
    // ------------------------------------------------------------------
    const fs::path payloadFile = tmp / "statement.json";
    const fs::path dsseFile = tmp / "statement.dsse.json";
    const std::string ptype = "application/vnd.in-toto+json";
    writeFile(payloadFile, R"({"_type":"https://in-toto.io/Statement/v1","subject":[{"name":"aegiscert"}]})");

    const CmdRes rSign = runCmd(bin + " dsse-sign --payload " + payloadFile.string() +
                                " --payload-type " + ptype + " --demo-seed --out " + dsseFile.string());
    MUST(rSign.rc == 0 && rSign.out.find("\"ok\":true") != std::string::npos, "dsse-sign failed: " + rSign.out);
    const std::string pubHex = extractJsonStr(rSign.out, "signerPubkeyHex");
    MUST(pubHex.size() == 64u, "Missing 64-hex signerPubkeyHex from dsse-sign");

    // 4a. Valid verification
    const CmdRes rVerOk = runCmd(bin + " dsse-verify " + dsseFile.string() +
                                 " --pubkey " + pubHex +
                                 " --expected-payload-type " + ptype +
                                 " --against-payload " + payloadFile.string());
    MUST(rVerOk.rc == 0 && rVerOk.out.find("\"ok\":true") != std::string::npos, "dsse-verify valid failed: " + rVerOk.out);

    // 4b. Mutant: payloadType swap (PAE confusion attack!)
    std::string envText = readFile(dsseFile);
    const size_t ptPos = envText.find(ptype);
    MUST(ptPos != std::string::npos, "payloadType not found in DSSE JSON");
    std::string swappedType = envText;
    swappedType.replace(ptPos, ptype.size(), "application/vnd.evil+json");
    const fs::path dsseSwapped = tmp / "swapped_type.dsse.json";
    writeFile(dsseSwapped, swappedType);
    const CmdRes rVerSwap = runCmd(bin + " dsse-verify " + dsseSwapped.string() + " --pubkey " + pubHex);
    MUST(rVerSwap.rc != 0, "DSSE PAE mutant (payloadType swap) was NOT rejected!");

    // 4c. Mutant: 1-byte tampered base64 payload
    std::string tamperedPayload = envText;
    const size_t plKey = tamperedPayload.find("\"payload\": \"");
    MUST(plKey != std::string::npos, "payload field not found");
    const size_t b64Pos = plKey + 12u;
    tamperedPayload[b64Pos] = (tamperedPayload[b64Pos] == 'A') ? 'B' : 'A';
    const fs::path dsseTampered = tmp / "tampered_payload.dsse.json";
    writeFile(dsseTampered, tamperedPayload);
    const CmdRes rVerTamp = runCmd(bin + " dsse-verify " + dsseTampered.string() + " --pubkey " + pubHex);
    MUST(rVerTamp.rc != 0, "DSSE tampered payload mutant was NOT rejected!");

    // 4d. Mutant: wrong pubkey
    std::string wrongPub = pubHex;
    wrongPub[0] = (wrongPub[0] == '0') ? '1' : '0';
    const CmdRes rVerWrongKey = runCmd(bin + " dsse-verify " + dsseFile.string() + " --pubkey " + wrongPub);
    MUST(rVerWrongKey.rc != 0, "DSSE wrong pubkey mutant was NOT rejected!");

    fs::remove_all(tmp);
    std::cout << "[PASS] aegiscert_raw_and_dsse_arch30_oracle: 4/4 assertions (raw LRAT, raw VIPR 1.0, raw Metamath, in-toto DSSE v1.0 PAE+Ed25519)\n";
    return 0;
}
