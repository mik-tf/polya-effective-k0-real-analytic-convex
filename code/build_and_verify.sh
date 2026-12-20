#!/usr/bin/env bash
set -euo pipefail

# Build and verify all code artifacts for polya-effective-k0-real-analytic-convex.
# Must be run from the paper root directory or anywhere inside it.
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPER_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
CODE_DIR="${PAPER_DIR}/code"
RESULTS_DIR="${PAPER_DIR}/results"
mkdir -p "${RESULTS_DIR}"

WORK_DIR="${PAPER_DIR}/.build_c99_work"
rm -rf "${WORK_DIR}"
mkdir -p "${WORK_DIR}"
trap 'rm -rf "${WORK_DIR}"' EXIT

# ---------------------------------------------------------------------------
# 1. Standalone zero-libm, zero-FMA outward-rounded C99 interval certifier
# ---------------------------------------------------------------------------
CERT_SRC="${CODE_DIR}/certify_effective_k0_c99.c"
CERT_O0="${WORK_DIR}/certify_effective_k0_O0"
CERT_O2="${WORK_DIR}/certify_effective_k0_O2"
CERT_OUT_O0="${WORK_DIR}/cert_out_O0.txt"
CERT_OUT_O2="${WORK_DIR}/cert_out_O2.txt"

CERT_CFLAGS=(-std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin)

echo "=== 1. Compiling zero-libm C99 interval certifier at -O0 and -O2 ==="
gcc "${CERT_CFLAGS[@]}" -O0 "${CERT_SRC}" -o "${CERT_O0}"
gcc "${CERT_CFLAGS[@]}" -O2 "${CERT_SRC}" -o "${CERT_O2}"

# Verify NEEDED shared libraries: libc.so.6 ONLY (ZERO libm.so.6!)
NEEDED_O0="$(readelf -d "${CERT_O0}" | awk '/\(NEEDED\)/ {print $NF}' | tr -d '[]' | sort | tr '\n' ' ' | sed 's/ *$//')"
NEEDED_O2="$(readelf -d "${CERT_O2}" | awk '/\(NEEDED\)/ {print $NF}' | tr -d '[]' | sort | tr '\n' ' ' | sed 's/ *$//')"
if [[ "${NEEDED_O0}" != "libc.so.6" || "${NEEDED_O2}" != "libc.so.6" ]]; then
  echo "FAIL: certifier linked unexpected libraries (O0='${NEEDED_O0}', O2='${NEEDED_O2}')" >&2
  exit 1
fi

CERT_FMA_O0="$(objdump -d "${CERT_O0}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
CERT_FMA_O2="$(objdump -d "${CERT_O2}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
if [[ "${CERT_FMA_O0}" -ne 0 || "${CERT_FMA_O2}" -ne 0 ]]; then
  echo "FAIL: FMA instructions in certifier (O0=${CERT_FMA_O0}, O2=${CERT_FMA_O2})" >&2
  exit 1
fi

"${CERT_O0}" > "${CERT_OUT_O0}"
"${CERT_O2}" > "${CERT_OUT_O2}"

CERT_SHA_O0="$(sha256sum "${CERT_OUT_O0}" | awk '{print $1}')"
CERT_SHA_O2="$(sha256sum "${CERT_OUT_O2}" | awk '{print $1}')"
if [[ "${CERT_SHA_O0}" != "${CERT_SHA_O2}" ]]; then
  echo "FAIL: certifier unoptimized and optimized output mismatch (${CERT_SHA_O0} vs ${CERT_SHA_O2})" >&2
  diff -u "${CERT_OUT_O0}" "${CERT_OUT_O2}" || true
  exit 1
fi

cp "${CERT_OUT_O2}" "${RESULTS_DIR}/certify_effective_k0_c99.txt"

# ---------------------------------------------------------------------------
# 2. Independent -lm C99 Hankel/Morawetz numerical corroboration
# ---------------------------------------------------------------------------
C_SRC="${CODE_DIR}/verify_effective_k0_hankel_morawetz.c"
BIN_O0="${WORK_DIR}/verify_effective_k0_hankel_morawetz_O0"
BIN_O2="${WORK_DIR}/verify_effective_k0_hankel_morawetz_O2"
OUT_O0="${WORK_DIR}/out_O0.txt"
OUT_O2="${WORK_DIR}/out_O2.txt"

CFLAGS_COMMON=(-std=c99 -Wall -Wextra -Werror -D_XOPEN_SOURCE=700 -ffp-contract=off -mno-fma)

echo "=== 2. Compiling C99 Hankel/Morawetz corroboration at -O0 and -O2 (FMA disabled) ==="
gcc "${CFLAGS_COMMON[@]}" -O0 "${C_SRC}" -lm -o "${BIN_O0}"
gcc "${CFLAGS_COMMON[@]}" -O2 "${C_SRC}" -lm -o "${BIN_O2}"

FMA_O0="$(objdump -d "${BIN_O0}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
FMA_O2="$(objdump -d "${BIN_O2}" | grep -Eic '\bv?fn?m(add|sub)' || true)"
if [[ "${FMA_O0}" -ne 0 || "${FMA_O2}" -ne 0 ]]; then
  echo "FAIL: FMA instructions detected in corroborator (O0=${FMA_O0}, O2=${FMA_O2})" >&2
  exit 1
fi

"${BIN_O0}" > "${OUT_O0}"
"${BIN_O2}" > "${OUT_O2}"

SHA_O0="$(sha256sum "${OUT_O0}" | awk '{print $1}')"
SHA_O2="$(sha256sum "${OUT_O2}" | awk '{print $1}')"
if [[ "${SHA_O0}" != "${SHA_O2}" ]]; then
  echo "FAIL: corroborator unoptimized and optimized output mismatch (${SHA_O0} vs ${SHA_O2})" >&2
  diff -u "${OUT_O0}" "${OUT_O2}" || true
  exit 1
fi

cp "${OUT_O2}" "${RESULTS_DIR}/verify_effective_k0_hankel_morawetz.txt"

cat > "${CODE_DIR}/c99_build_check.log" <<EOF
C99 interval certifier and Hankel/Morawetz corroboration build and parity check

[Certifier]
Source: code/certify_effective_k0_c99.c
Role: standalone outward-rounded IEEE-754 interval certifier (proof-supporting certificate; zero libm)
Flags: -std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin
NEEDED(-O0)=${NEEDED_O0}
NEEDED(-O2)=${NEEDED_O2}
FMA=0 (objdump -d O0=${CERT_FMA_O0}, O2=${CERT_FMA_O2})
CERT_SHA256(-O0)=${CERT_SHA_O0}
CERT_SHA256(-O2)=${CERT_SHA_O2}
Parity: -O0 == -O2 (byte-identical)

[Corroborator]
Source: code/verify_effective_k0_hankel_morawetz.c
Role: double-precision numerical corroboration (evidence only; uses -lm Bessel/Hankel functions)
Flags: -std=c99 -Wall -Wextra -Werror -D_XOPEN_SOURCE=700 -ffp-contract=off -mno-fma -lm
FMA=0 (objdump -d O0=${FMA_O0}, O2=${FMA_O2})
SHA256(-O0)=${SHA_O0}
SHA256(-O2)=${SHA_O2}
Parity: -O0 == -O2 (byte-identical)
EOF

echo "=== 3. Running exact-rational (zero-float) verifier ==="
python3 -I "${CODE_DIR}/verify_effective_k0_constants_exact.py" > "${RESULTS_DIR}/verify_effective_k0_constants_exact.txt"

echo "=== 4. Running 2D/3D geometry and beam numerical corroboration ==="
python3 -I "${CODE_DIR}/verify_effective_k0_geometries.py" > "${RESULTS_DIR}/verify_effective_k0_geometries.txt"

cat > "${RESULTS_DIR}/build_and_parity.log" <<EOF
Build and parity verification summary
1. code/certify_effective_k0_c99.c: compiled cleanly (-std=c99 -Wall -Wextra -Werror -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin, NO -lm)
   NEEDED: libc.so.6 ONLY (O0=${NEEDED_O0}, O2=${NEEDED_O2})
   FMA=0 (O0=${CERT_FMA_O0}, O2=${CERT_FMA_O2})
   -O0 == -O2 (byte-identical SHA-256: ${CERT_SHA_O2})
   Output archived: results/certify_effective_k0_c99.txt
2. code/verify_effective_k0_hankel_morawetz.c: compiled cleanly (-std=c99 -Wall -Wextra -Werror -D_XOPEN_SOURCE=700 -ffp-contract=off -mno-fma -lm)
   FMA=0 (O0=${FMA_O0}, O2=${FMA_O2})
   -O0 == -O2 (byte-identical SHA-256: ${SHA_O2})
   Output archived: results/verify_effective_k0_hankel_morawetz.txt
3. code/verify_effective_k0_constants_exact.py (zero floats): PASS
   Output archived: results/verify_effective_k0_constants_exact.txt
4. code/verify_effective_k0_geometries.py (double-precision corroboration): PASS
   Output archived: results/verify_effective_k0_geometries.txt
EOF

echo "ALL BUILD AND PARITY CHECKS PASSED (ZERO-LIBM CERTIFIER + CORROBORATOR, FMA=0, -O0 == -O2)."
