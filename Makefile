UNAME_S := $(shell uname -s)

OPENSSL3_CFLAGS ?= $(shell \
  if [ -f /usr/include/openssl-3/openssl/opensslv.h ]; then echo "-I/usr/include/openssl-3"; \
  elif command -v pkg-config >/dev/null 2>&1 && pkg-config --exists openssl 2>/dev/null; then pkg-config --cflags openssl; \
  elif [ -d /opt/homebrew/opt/openssl@3/include ]; then echo "-I/opt/homebrew/opt/openssl@3/include"; \
  elif [ -d /usr/local/opt/openssl@3/include ]; then echo "-I/usr/local/opt/openssl@3/include"; \
  fi)
OPENSSL3_LDFLAGS ?= $(shell \
  if [ -f /usr/lib/openssl-3/libcrypto.so ]; then echo "-L/usr/lib/openssl-3"; \
  elif command -v pkg-config >/dev/null 2>&1 && pkg-config --exists openssl 2>/dev/null; then pkg-config --libs-only-L openssl; \
  elif [ -d /opt/homebrew/opt/openssl@3/lib ]; then echo "-L/opt/homebrew/opt/openssl@3/lib"; \
  elif [ -d /usr/local/opt/openssl@3/lib ]; then echo "-L/usr/local/opt/openssl@3/lib"; \
  fi)

CXX ?= g++
ifeq ($(UNAME_S),Darwin)
  STRIP_CMD := strip -x
  PORTABLE_REL_LDFLAGS :=
else
  STRIP_CMD := strip -s
  PORTABLE_REL_LDFLAGS := -static-libstdc++ -static-libgcc -Wl,--as-needed
endif

CXXFLAGS := -std=c++20 -Wall -Wextra -Werror -Wno-psabi -Iinclude $(OPENSSL3_CFLAGS)
OPTFLAGS := -O3
ASANFLAGS := -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer
LDFLAGS := $(OPENSSL3_LDFLAGS) -lssl -lcrypto -lpthread
REL_LDFLAGS := $(OPENSSL3_LDFLAGS) $(PORTABLE_REL_LDFLAGS) -lssl -lcrypto -lpthread
ROCQ ?= rocq

.PHONY: all verify-tcb verify-rocq build test lint clean

all: verify-tcb build test

verify-tcb:
	@test "$$(wc -l < include/aegiscert_core_tcb.hpp)" -lt 1000
	@test "$$(wc -l < include/aegiscert_metamath_tcb.hpp)" -lt 250
	@test "$$(wc -l < include/aegiscert_packed_poly_nmod_tcb.hpp)" -lt 250
	@if grep -En '(#include <filesystem>|#include <fstream>|fork\(|execv|popen\(|socket\(|curl_easy)' \
	  include/aegiscert_core_tcb.hpp include/aegiscert_metamath_tcb.hpp include/aegiscert_packed_poly_nmod_tcb.hpp; then \
	  echo "ERROR: Forbidden I/O or process primitive in TCB header" >&2; exit 1; \
	fi
	@if grep -En '^[[:space:]]*(Admitted|Axiom|Parameter|Conjecture)[[:space:].]' rocq/AegisCertSoundness.v; then \
	  echo "ERROR: Forbidden axiom or Admitted in AegisCertSoundness.v" >&2; exit 1; \
	fi
	@echo "[TCB GATE PASS] Core <1000 LOC, Metamath <250 LOC, PackedNmod <250 LOC, zero I/O, zero axioms."

verify-rocq: verify-tcb
	@tmp_assump=$$(mktemp); tmp_chk=$$(mktemp); \
	trap 'rm -f "$$tmp_assump" "$$tmp_chk"' EXIT; \
	$(ROCQ) compile -Q rocq AegisCert rocq/AegisCertSoundness.v > "$$tmp_assump"; \
	test "$$(grep -c 'Closed under the global context' "$$tmp_assump")" -eq 21; \
	$(ROCQ) check -o -Q rocq AegisCert AegisCert.AegisCertSoundness > "$$tmp_chk" 2>&1; \
	grep -Fq '* Axioms: <none>' "$$tmp_chk"; \
	grep -Fq 'Modules were successfully checked' "$$tmp_chk"; \
	echo "[ROCQ GATE PASS] 21/21 closed theorems verified by rocq check -o (* Axioms: <none>)."

bin/aegiscert: src/native/aegiscert_cli.cpp include/aegiscert_core_tcb.hpp include/aegiscert_metamath_tcb.hpp include/aegiscert_packed_poly_nmod_tcb.hpp include/aegiscert_kernel.hpp include/aegiscert_raw_and_dsse.hpp include/aegiscert_lean_audit.hpp include/aegiscert_spec_readback.hpp
	@mkdir -p bin
	$(CXX) $(OPTFLAGS) $(CXXFLAGS) src/native/aegiscert_cli.cpp $(REL_LDFLAGS) -o $@
	$(STRIP_CMD) $@
	chmod 755 $@

build: verify-tcb bin/aegiscert

lint:
	$(CXX) -fsyntax-only $(CXXFLAGS) src/native/aegiscert_cli.cpp
	$(CXX) -fsyntax-only $(CXXFLAGS) test/aegiscert_public_oss_oracle.cpp
	$(CXX) -fsyntax-only -std=c++20 -Wall -Wextra -Werror test/aegiscert_raw_and_dsse_arch30_oracle.cpp
	$(CXX) -fsyntax-only -std=c++20 -Wall -Wextra -Werror test/aegiscert_lean_audit_arch30_oracle.cpp
	$(CXX) -fsyntax-only -std=c++20 -Wall -Wextra -Werror $(OPENSSL3_CFLAGS) test/aegiscert_spec_fidelity_al_cap_0206_arch30_oracle.cpp

test: build
	@mkdir -p build
	$(CXX) $(ASANFLAGS) $(CXXFLAGS) test/aegiscert_public_oss_oracle.cpp $(LDFLAGS) -o build/aegiscert-public-oracle-asan
	$(CXX) $(OPTFLAGS) $(CXXFLAGS) test/aegiscert_public_oss_oracle.cpp $(LDFLAGS) -o build/aegiscert-public-oracle-o3
	$(CXX) $(ASANFLAGS) -std=c++20 -Wall -Wextra -Werror test/aegiscert_raw_and_dsse_arch30_oracle.cpp -o build/aegiscert-raw-dsse-oracle-asan
	$(CXX) $(ASANFLAGS) -std=c++20 -Wall -Wextra -Werror test/aegiscert_lean_audit_arch30_oracle.cpp -o build/aegiscert-lean-audit-oracle-asan
	$(CXX) $(ASANFLAGS) $(CXXFLAGS) test/aegiscert_spec_fidelity_al_cap_0206_arch30_oracle.cpp $(LDFLAGS) -o build/aegiscert-spec-fid-oracle-asan
	./build/aegiscert-public-oracle-asan ./bin/aegiscert
	./build/aegiscert-public-oracle-o3 ./bin/aegiscert
	./build/aegiscert-raw-dsse-oracle-asan ./bin/aegiscert
	./build/aegiscert-lean-audit-oracle-asan ./bin/aegiscert
	./build/aegiscert-spec-fid-oracle-asan ./bin/aegiscert

clean:
	rm -rf bin/ build/ obj/ dist/ rocq/*.vo rocq/*.vok rocq/*.vos rocq/*.glob rocq/.*.aux
