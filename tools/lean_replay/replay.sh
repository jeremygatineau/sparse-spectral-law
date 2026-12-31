#!/usr/bin/env bash
# Kernel replay of the compiled Lean library (`make lean-replay`).
#
# Needs the .olean files of a prior `make lean`; it compiles nothing in the
# project and writes nothing under SparseLaw. Three stages:
#
#  1. leanchecker --fresh SparseLaw: Lean's own kernel re-checks every
#     declaration of the whole import closure of SparseLaw (this library, the
#     library of Coste and Zhu, mathlib, its dependencies and the Lean core),
#     added one at a time to an empty environment. Unsafe and partial
#     declarations are skipped; safe declarations cannot refer to them.
#  2. leanexport writes the declarations of this library, closed under dependencies down to the Lean core, as
#     an export file.
#  3. Three external checkers re-check that file from scratch: nanoda_bin
#     (with only propext, Classical.choice and Quot.sound permitted), and
#     con-leche and its port con-ron.
#
# Before that it checks that the object files are up to date with the sources
# and the dependency checkouts match the manifest, and runs a negative
# control: a false theorem added without kernel checking must be rejected by
# every checker. Any failure exits non-zero. The output is also written to
# .local/lean-replay/replay-<UTC time>.log.
#
# leanchecker comes with Lean. leanexport, nanoda_bin, con-leche and con-ron must be on the PATH.
#
# Environment: LEAN_BIN (directory put first on the PATH), REPLAY_DIR (log and
# scratch directory), REPLAY_JOBS (con-leche and con-ron workers, default 1),
# KEEP_EXPORT=1 to keep the export file.
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
lean_dir=$root
[ -z "${LEAN_BIN:-}" ] || export PATH="$LEAN_BIN:$PATH"
out=${REPLAY_DIR:-$root/.local/lean-replay}
jobs=${REPLAY_JOBS:-1}
lib=SparseLaw
own=$lib
mkdir -p "$out"
stamp=$(date -u +%Y%m%dT%H%M%SZ)
log=$out/replay-$stamp.log
exec > >(tee "$log") 2>&1

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

fail() { echo "REPLAY FAILED: $*"; exit 1; }

# Run a command, report wall time and peak resident memory, keep its output.
step_log=""
step() {
  local name=$1; shift
  step_log=$tmp/$name.out
  echo "--- $name: $*"
  local rc=0
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -q -f "%e %M" -o "$tmp/$name.time" "$@" >"$step_log" 2>&1 || rc=$?
    read -r secs kb <"$tmp/$name.time" || true
    printf -- "--- %s: exit %d, %s s wall, %d MB peak\n" "$name" "$rc" "${secs:-?}" "$(( ${kb:-0} / 1024 ))"
  else
    local t0=$SECONDS
    "$@" >"$step_log" 2>&1 || rc=$?
    printf -- "--- %s: exit %d, %d s wall\n" "$name" "$rc" "$(( SECONDS - t0 ))"
  fi
  return $rc
}

cd "$lean_dir"

echo "== Kernel replay of SparseLaw, $(date -u +%Y-%m-%dT%H:%M:%SZ)"
rev=$(git -C "$root" rev-parse --verify HEAD 2>/dev/null || echo uncommitted)
status=$(git -C "$root" status --porcelain --untracked-files=all -- SparseLaw SparseLaw.lean lakefile.toml lake-manifest.json lean-toolchain tools/lean_replay)
changed=$(grep -E '\.lean$|lakefile|lake-manifest|lean-toolchain|replay\.sh$' <<<"$status" || true)
if [ -n "$changed" ]; then
  echo "Sources: $rev-dirty ($(echo "$changed" | wc -l) Lean or build files differ from the commit)"
  echo "$changed" | sed 's/^/  /'
else
  echo "Sources: $rev"
fi
echo "Toolchain: $(lean --version)"
for t in leanchecker leanexport nanoda_bin con-leche con-ron; do
  printf '  %-12s sha256 %s\n' "$t" "$(sha256sum "$(command -v $t)" | cut -c1-16)"
done
echo "  nanoda_bin: $(nanoda_bin --help 2>&1 | head -1)"

echo
echo "== Dependencies (manifest revision; checkout matches it and has no modified tracked files)"
for name in $(jq -r '.packages[].name' lake-manifest.json); do
  want=$(jq -r --arg n "$name" '.packages[] | select(.name == $n) | .rev' lake-manifest.json)
  have=$(git -C ".lake/packages/$name" rev-parse HEAD 2>/dev/null || echo missing)
  [ "$want" = "$have" ] || fail "checkout of $name is $have, not the manifest's $want"
  [ -z "$(git -C ".lake/packages/$name" status --porcelain --untracked-files=no)" ] \
    || fail "checkout of $name has modified files"
  printf '  %-18s %s ok\n' "$name" "$want"
done

echo
echo "== Object files up to date"
step up-to-date lake build --no-build -q "$lib" || { tail -20 "$step_log"; fail "lake build --no-build: run make lean first"; }

echo
echo "== Import closure of $lib"
names=$tmp/names.txt
step closure lake env lean --run tools/lean_replay/Closure.lean \
  "$lib" "$names" SparseLaw || { cat "$step_log"; fail "closure"; }
closure=$out/closure-$stamp.tsv
grep -v '^#' "$step_log" >"$closure"
awk -F'\t' '{m[$2]++; c[$2]+=$3; r[$2]+=$4; M++; C+=$3; R+=$4}
  END {printf "  %-18s %8s %10s %10s\n", "package", "modules", "constants", "replayable";
       for (k in m) printf "  %-18s %8d %10d %10d\n", k, m[k], c[k], r[k] | "sort";
       close("sort"); printf "  %-18s %8d %10d %10d\n", "total", M, C, R}' "$closure"
grep '^#distinct' "$step_log" | awk -F'\t' '{print "  distinct constant names: " $2}'
grep '^#duplicates' "$step_log" | awk -F'\t' \
  '{print "  names defined in two modules: " $2 " identical copies, " $3 " differing (one copy replayed):"}'
grep '^#duplicate	' "$step_log" | cut -f2 | sed 's/^/    /'
read -r _ nnames nomit < <(grep '^#names' "$step_log")
read -r nmod nconst nrep < <(awk -F'\t' '{M++; C+=$3; R+=$4} END {print M, C, R}' "$closure")
read -r nlocal _ < <(awk -F'\t' '$2 == "SparseLaw" {M++; R+=$4} END {print M, R}' "$closure")
echo "  per-module counts: $closure"

echo
echo "== Negative control: a false theorem added without kernel checking"
mkdir -p "$tmp/neg"
cat >"$tmp/neg/BadKernel.lean" <<'EOF'
import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `BadKernel.bad, levelParams := [], type := mkConst ``False,
                      value := mkConst ``True.intro })
theorem BadKernel.oneEqTwo : 1 = 2 := BadKernel.bad.elim
EOF
(cd "$tmp/neg" && lean -o BadKernel.olean BadKernel.lean) || fail "could not compile the negative control"
if LEAN_PATH=$tmp/neg leanchecker BadKernel >"$tmp/neg/lc.out" 2>&1; then
  fail "leanchecker accepted the negative control"
fi
echo "  leanchecker rejects: $(grep -m1 'while replaying' "$tmp/neg/lc.out")"
LEAN_PATH=$tmp/neg leanexport BadKernel -- BadKernel.oneEqTwo >"$tmp/neg/bad.ndjson"
jq -n --arg f "$tmp/neg/bad.ndjson" '{export_file_path: $f,
  permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
  unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true,
  print_success_message: true}' >"$tmp/neg/nanoda.json"
if nanoda_bin "$tmp/neg/nanoda.json" >"$tmp/neg/nanoda.out" 2>&1; then
  fail "nanoda_bin accepted the negative control"
fi
echo "  nanoda_bin rejects: $(grep -m1 -E 'panicked|error|failed' "$tmp/neg/nanoda.out" || head -1 "$tmp/neg/nanoda.out")"
for c in con-leche con-ron; do
  if $c --jobs=1 "$tmp/neg/bad.ndjson" >"$tmp/neg/$c.out" 2>&1; then
    fail "$c accepted the negative control"
  fi
  echo "  $c rejects: $(tail -1 "$tmp/neg/$c.out")"
done
# The same rejection in the --fresh mode of stage 1 (about a minute: it replays the Lean core too).
if LEAN_PATH=$tmp/neg leanchecker --fresh BadKernel >"$tmp/neg/lcf.out" 2>&1; then
  fail "leanchecker --fresh accepted the negative control"
fi
echo "  leanchecker --fresh rejects: $(grep -m1 'while replaying' "$tmp/neg/lcf.out")"

echo
echo "== Stage 1: leanchecker --fresh $lib (Lean kernel, whole closure)"
step leanchecker lake env leanchecker --fresh --verbose "$lib" || {
  cat "$step_log"; fail "leanchecker rejected a declaration"; }
sed 's/^/  /' "$step_log"
lc_time=$(cut -d' ' -f1 "$tmp/leanchecker.time" 2>/dev/null || echo "?")

echo
echo "== Stage 2: leanexport, dependency closure of the $nnames declarations of $own"
[ "${nomit:-1}" = 0 ] || fail "$nomit declarations cannot be named on the leanexport command line"
export_file=$out/export.ndjson
echo "--- leanexport $lib -- <$nnames names>"
t0=$SECONDS
# shellcheck disable=SC2046
lake env leanexport "$lib" -- $(cat "$names") >"$export_file" 2>"$tmp/export.err" \
  || { cat "$tmp/export.err"; fail "leanexport"; }
# leanexport can report a panic and still exit zero, including on a malformed export.
if grep -q PANIC "$tmp/export.err"; then cat "$tmp/export.err"; fail "leanexport reported a panic; see the diagnostic above"; fi
echo "--- leanexport: $(( SECONDS - t0 )) s wall, $(( $(stat -c %s "$export_file") / 1048576 )) MB," \
  "sha256 $(sha256sum "$export_file" | cut -c1-16)"
grep -oE '^\{"(axiom|def|thm|opaque|quot|inductive)"' "$export_file" | sort | uniq -c \
  | awk '{gsub(/[{"]/, "", $2); printf "  %s %s", $2, $1} END {print ""}'
echo "  axioms in the export: $(python3 -I -c '
import json, sys
names, axioms = {0: ""}, []
for line in open(sys.argv[1]):
    if not line.startswith(("{\"in\":", "{\"axiom\":")):
        continue
    r = json.loads(line)
    if "in" in r:
        e = r.get("str") or r.get("num")
        part = e["str"] if "str" in r else str(e["i"])
        names[r["in"]] = (names[e["pre"]] + "." if e["pre"] else "") + part
    elif "axiom" in r:
        axioms.append(names[r["axiom"]["name"]])
print(", ".join(axioms))' "$export_file")"

echo
echo "== Stage 3: external checkers on the export"
jq -n --arg f "$export_file" '{export_file_path: $f,
  permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
  unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true,
  print_success_message: true}' >"$tmp/nanoda.json"
step nanoda nanoda_bin "$tmp/nanoda.json" || { tail -20 "$step_log"; fail "nanoda_bin rejected the export"; }
grep -q 'with no typechecker errors' "$step_log" || { cat "$step_log"; fail "nanoda_bin gave no verdict"; }
sed 's/^/  /' "$step_log"
nanoda_n=$(grep -oE 'Checked [0-9]+ declarations' "$step_log" | grep -oE '[0-9]+')
declare -A con_n
for c in con-leche con-ron; do
  step "$c" "$c" --verified --jobs="$jobs" "$export_file" || {
    tail -20 "$step_log"; fail "$c did not accept the export"; }
  grep -q 'accepted .* declarations' "$step_log" || { cat "$step_log"; fail "$c gave no verdict"; }
  sed 's/^/  /' "$step_log"
  con_n[$c]=$(grep -oE 'accepted [0-9]+ declarations' "$step_log" | grep -oE '[0-9]+')
done

[ "${KEEP_EXPORT:-0}" = 1 ] || rm -f "$export_file"
echo
echo "== Summary"
echo "Sources $rev$([ -n "$changed" ] && echo -dirty), Lean 4.36.0, mathlib as pinned in lake-manifest.json."
echo "1. leanchecker --fresh $lib (Lean's kernel, from an empty environment): accepted all"
echo "   $nrep safe declarations of the $nmod modules of the import closure ($nconst constants in all;"
echo "   $(( nconst - nrep )) unsafe or partial ones are not sent to the kernel), in ${lc_time} s."
echo "   This covers $own, spectralEdgeCheck, mathlib, its dependencies and the Lean core."
echo "2. leanexport: the dependency closure of the $nnames safe declarations of the $nlocal modules"
echo "   of $own, down to the Lean core."
echo "3. On that export: nanoda_bin checked $nanoda_n declarations with only propext, Classical.choice"
echo "   and Quot.sound permitted; con-leche --verified accepted ${con_n[con-leche]} and con-ron --verified ${con_n[con-ron]}."
echo "Each checker rejected the negative control. Log: $log"
