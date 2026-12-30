#!/usr/bin/env bash
# Reproducible zero-libm C99 build, machine-code & symbol audit, 3-way
# (-O0 == -O2 == UBSan/ASan+UBSan) parity verification, and 6/6 negative sabotage suite vs positive control for:
#   plaplacian-convex-well-conical-ratio-lower-bound
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${1:-$SCRIPT_DIR/build_replay}"
mkdir -p "$OUT_DIR"

CC="${CC:-gcc}"
FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -mno-80387 -fno-builtin"

audit_bin() {
  local b="$1" label="$2"
  local disasm syms dyn insn_cnt f q x libm_cnt bad_sym m=0
  disasm=$(objdump -d --no-show-raw-insn "$b")
  syms=$(nm -u "$b")
  dyn=$(readelf -d "$b")
  insn_cnt=$(printf '%s\n' "$disasm" | awk -F'\t' 'NF>=2 && $2 != "" {c++} END {print c+0}')
  f=$(printf '%s\n' "$disasm" | awk -F'\t' 'NF>=2 && $2 ~ /^(vf(n?m)(add|sub))/ {c++} END {print c+0}')
  q=$(printf '%s\n' "$disasm" | awk -F'\t' 'NF>=2 && $2 ~ /^(v?sqrt[sp][sd]|fsqrt)([[:space:]]|$)/ {c++} END {print c+0}')
  x=$(printf '%s\n' "$disasm" | awk -F'\t' 'NF>=2 && $2 ~ /^(f(ld|st|add|sub|mul|div|ild|ist)[a-z0-9]*|fsin|fcos|fsincos|fptan|fpatan|fyl2x|fyl2xp1|f2xm1)([[:space:]]|$)/ {c++} END {print c+0}')
  libm_cnt=$(printf '%s\n' "$dyn" | awk '/NEEDED/ && /libm\.so/ {c++} END {print c+0}')
  bad_sym=$(printf '%s\n' "$syms" | awk '{print $NF}' | sed 's/@.*//' | awk '
    !/^(__libc_start_main|__cxa_finalize|__gmon_start__|__stack_chk_fail|__printf_chk|__fprintf_chk|__sprintf_chk|__snprintf_chk|_ITM_deregisterTMCloneTable|_ITM_registerTMCloneTable|printf|fprintf|sprintf|snprintf|puts|putchar|fwrite|fflush|strcmp|strncmp|strlen|atoi|strtol|exit|abort|malloc|free|calloc|realloc|memcpy|memset|memmove)$/ {print}
  ')
  if [ -n "$bad_sym" ]; then
    m=$(printf '%s\n' "$bad_sym" | wc -l)
    echo "${label}: unexpected external symbols: $bad_sym" >&2
  fi
  echo "${label}: insns=$insn_cnt FMA=$f hwsqrt=$q x87=$x libm=$libm_cnt bad_math_sym=$m"
  [ "$insn_cnt" -gt 0 ]
  [ "$f$q$x$libm_cnt$m" = "00000" ]
}

echo "=== Compiler Info ==="
$CC --version | head -n 1

$CC $FLAGS -O0 -o "$OUT_DIR/cert_O0" "$SCRIPT_DIR/cert_plaplacian_cone.c"
$CC $FLAGS -O2 -o "$OUT_DIR/cert_O2" "$SCRIPT_DIR/cert_plaplacian_cone.c"
$CC $FLAGS -O1 -fsanitize=undefined -fno-sanitize-recover=all -o "$OUT_DIR/cert_ubsan" "$SCRIPT_DIR/cert_plaplacian_cone.c"

audit_bin "$OUT_DIR/cert_O0" "cert_O0"
audit_bin "$OUT_DIR/cert_O2" "cert_O2"

if ! "$OUT_DIR/cert_O0" > "$OUT_DIR/cert_O0.txt"; then
  echo "unsabotaged control cert_O0 failed" >&2
  exit 1
fi
if ! "$OUT_DIR/cert_O2" > "$OUT_DIR/cert_O2.txt"; then
  echo "unsabotaged control cert_O2 failed" >&2
  exit 1
fi
if ! "$OUT_DIR/cert_ubsan" > "$OUT_DIR/cert_ubsan.txt"; then
  echo "unsabotaged control cert_ubsan failed" >&2
  exit 1
fi

h0=$(sha256sum "$OUT_DIR/cert_O0.txt" | awk '{print $1}')
h2=$(sha256sum "$OUT_DIR/cert_O2.txt" | awk '{print $1}')
hu=$(sha256sum "$OUT_DIR/cert_ubsan.txt" | awk '{print $1}')
[ "$h0" = "$h2" ]
[ "$h0" = "$hu" ]
cmp "$OUT_DIR/cert_O0.txt" "$OUT_DIR/cert_O2.txt"
cmp "$OUT_DIR/cert_O0.txt" "$OUT_DIR/cert_ubsan.txt"

if [ "$(ulimit -v)" = "unlimited" ]; then
  $CC $FLAGS -O1 -fsanitize=undefined,address -fno-sanitize-recover=all -o "$OUT_DIR/cert_san" "$SCRIPT_DIR/cert_plaplacian_cone.c"
  if ! "$OUT_DIR/cert_san" > "$OUT_DIR/cert_san.txt"; then
    echo "unsabotaged control cert_san failed" >&2
    exit 1
  fi
  hs=$(sha256sum "$OUT_DIR/cert_san.txt" | awk '{print $1}')
  echo "-O0 == -O2 == ASan+UBSan SHA256: $h0 == $h2 == $hs"
  [ "$h0" = "$hs" ]
  cmp "$OUT_DIR/cert_O0.txt" "$OUT_DIR/cert_san.txt"
else
  echo "-O0 == -O2 == UBSan SHA256: $h0 == $h2 == $hu"
fi

if ! "$OUT_DIR/cert_O2" --sabotage > "$OUT_DIR/sabotage.txt"; then
  echo "sabotage suite failed" >&2
  exit 1
fi
if grep -q 'SAB=UNEXPECTED PASS' "$OUT_DIR/sabotage.txt"; then echo "sabotaged mutant unexpectedly passed" >&2; exit 1; fi
grep -q '^ALL 6/6 SABOTAGE TARGETS CLEANLY REJECTED \[PASS\]$' "$OUT_DIR/sabotage.txt"
echo "Sabotage: ALL 6/6 PASS"

echo "REPLAY OK"
