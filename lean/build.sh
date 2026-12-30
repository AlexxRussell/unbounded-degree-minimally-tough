#!/usr/bin/env bash
# Builds and checks the formalization with stock Lean 4.37.1, Std only.
# Lean is taken from $LEAN_BIN, else $ELAN_HOME/toolchains, else PATH.
# Optional wrapper directory $LEAN_OPS containing compile_slot.sh and memguard.sh.
# Without LEAN_OPS the commands run directly.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
HERE="$PWD"
fail() { echo "FAIL: $*" >&2; exit 1; }

TOOLCHAIN="leanprover--lean4---v4.37.1"
if [ -z "${LEAN_BIN:-}" ]; then
  if [ -n "${ELAN_HOME:-}" ] && [ -x "$ELAN_HOME/toolchains/$TOOLCHAIN/bin/lean" ]; then
    LEAN_BIN="$ELAN_HOME/toolchains/$TOOLCHAIN/bin"
  elif [ -x "$HOME/.local/share/left-to-solve/elan/toolchains/$TOOLCHAIN/bin/lean" ]; then
    LEAN_BIN="$HOME/.local/share/left-to-solve/elan/toolchains/$TOOLCHAIN/bin"
  else
    LEAN_BIN="$(dirname "$(command -v lean || true)")"
  fi
fi
[ -x "$LEAN_BIN/lean" ] || fail "lean not found, set ELAN_HOME or LEAN_BIN"
export PATH="$LEAN_BIN:$PATH"
VERSION="$(lean --version)"
case "$VERSION" in *"version 4.37.1,"*) ;; *) fail "expected Lean 4.37.1, got: $VERSION" ;; esac

export LEAN_MEMGUARD_POLL="${LEAN_MEMGUARD_POLL:-0.25}"
run() {
  if [ -n "${LEAN_OPS:-}" ] && [ -f "$LEAN_OPS/compile_slot.sh" ]; then
    bash "$LEAN_OPS/compile_slot.sh" -- bash "$LEAN_OPS/memguard.sh" -- "$@"
  else
    "$@"
  fi
}

MODULES=(Hasanvand/Defs Hasanvand/Binom Hasanvand/Base Hasanvand/Double AuditHasanvand)
ROOTS=(Hasanvand.Double AuditHasanvand)

echo "== source checks"
SOURCES=()
for m in "${MODULES[@]}"; do SOURCES+=("$m.lean"); done
listed="$(printf '%s\n' "${SOURCES[@]}" | sort)"
present="$(find . -name '*.lean' -not -path './.build/*' | sed 's|^\./||' | sort)"
[ "$listed" = "$present" ] || fail "module list does not match the .lean files present"
if grep -nE '\b(sorry|admit|native_decide|set_option|axiom|unsafe|implemented_by|extern|sorryAx|ofReduceBool)\b' "${SOURCES[@]}"; then
  fail "forbidden token"
fi
if grep -nE 'import +(Mathlib|Batteries|Aesop|Lean)' "${SOURCES[@]}"; then fail "forbidden import"; fi
EMDASH="$(printf '\342\200\224')"
if grep -n "$EMDASH" "${SOURCES[@]}" build.sh crosscheck.sh; then fail "em dash"; fi
USERS="/Us""ers/"
if grep -n "$USERS" "${SOURCES[@]}" build.sh crosscheck.sh; then fail "hardcoded home path"; fi
for f in "${SOURCES[@]}"; do [ "$(head -n 1 "$f")" = "module" ] || fail "$f is not in module mode"; done
grep -q '^theorem hasanvand_conjecture_4_1 :$' Hasanvand/Double.lean || fail "target signature"

PIDS=()
trap 'for p in ${PIDS[@]+"${PIDS[@]}"}; do kill "$p" 2>/dev/null || true; done' EXIT
replay() {
  (
    start="$(date +%s)"
    rc=0
    run leanchecker -v --fresh "$1" > "logs/leanchecker-$1.log" 2>&1 || rc=$?
    echo "$(( $(date +%s) - start ))" > "logs/leanchecker-$1.seconds"
    exit "$rc"
  ) &
  PIDS+=("$!")
}

echo "== compile"
rm -rf .build
mkdir -p .build/Hasanvand logs
export LEAN_PATH="$HERE/.build"
: > logs/compile.log
for m in "${MODULES[@]}"; do
  echo "-- $m" | tee -a logs/compile.log
  if ! run lean -t0 -j2 -DwarningAsError=true -o ".build/$m.olean" -i ".build/$m.ilean" "$m.lean" > logs/one.log 2>&1; then
    cat logs/one.log; fail "compile $m"
  fi
  cat logs/one.log >> logs/compile.log
  if grep -qE 'warning|error' logs/one.log; then cat logs/one.log; fail "diagnostics in $m"; fi
  if [ "$m" = AuditHasanvand ]; then cp logs/one.log axioms.txt; elif [ -s logs/one.log ]; then fail "unexpected output in $m"; fi
  for r in "${ROOTS[@]}"; do if [ "${m//\//.}" = "$r" ]; then replay "$r"; fi; done
done
rm -f logs/one.log

echo "== axioms"
cat axioms.txt
[ "$(grep -c "depends on axioms\|does not depend on any axioms" axioms.txt)" = "$(grep -c '^#print axioms' AuditHasanvand.lean)" ] || fail "missing axiom report"
bad="$(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' axioms.txt | tr ',' '\n' | tr -d ' ' | sort -u | grep -vxE 'propext|Classical.choice|Quot.sound' || true)"
[ -z "$bad" ] || fail "unexpected axioms: $bad"

echo "== leanchecker -v --fresh ${ROOTS[*]}"
bad=""
for i in "${!ROOTS[@]}"; do wait "${PIDS[$i]}" || bad="$bad ${ROOTS[$i]}"; done
for r in "${ROOTS[@]}"; do tail -n 3 "logs/leanchecker-$r.log"; done
[ -z "$bad" ] || fail "leanchecker:$bad"
CHECK=()
for r in "${ROOTS[@]}"; do CHECK+=("$r:$(cat "logs/leanchecker-$r.seconds")"); done

echo "== receipt"
sha() { shasum -a 256 "$1" | awk '{print $1}'; }
{
  echo '{'
  echo '  "status": "ok",'
  echo "  \"finished\": \"$(date -u +%Y-%m-%dT%H:%M:%SZ)\","
  echo "  \"lean\": \"$VERSION\","
  echo '  "theorems": ["Hasanvand.hasanvand_conjecture_4_1", "Hasanvand.minimally_tough_Gk", "Hasanvand.exact_edge_drop_Gk", "Hasanvand.minimally_tough_Hk"],'
  echo '  "axioms_allowed": ["propext", "Classical.choice", "Quot.sound"],'
  echo '  "flags": "-t0 -j2 -DwarningAsError=true",'
  echo '  "leanchecker_fresh_seconds": {'
  for i in "${!CHECK[@]}"; do
    sep=','; [ "$i" -eq $(( ${#CHECK[@]} - 1 )) ] && sep=''
    echo "    \"${CHECK[$i]%%:*}\": ${CHECK[$i]##*:}$sep"
  done
  echo '  },'
  echo '  "sha256": {'
  for f in "${SOURCES[@]}" build.sh crosscheck.sh; do echo "    \"$f\": \"$(sha "$f")\","; done
  for m in "${MODULES[@]}"; do echo "    \".build/$m.olean\": \"$(sha ".build/$m.olean")\","; done
  echo "    \"axioms.txt\": \"$(sha axioms.txt)\""
  echo '  }'
  echo '}'
} > receipt.json
python3 -I -c 'import json,sys; json.load(open(sys.argv[1]))' receipt.json 2>/dev/null || fail "receipt.json is not valid JSON"
echo "BUILD OK"
