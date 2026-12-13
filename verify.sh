#!/usr/bin/env bash
# Run in a fresh directory. Set LEAN_BIN to the bin folder of the pinned distribution if needed.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n ${LEAN_BIN:-} ]]; then export PATH="$LEAN_BIN:$PATH"; fi
if (( $# > 1 )); then echo "usage: ./verify.sh [--all]" >&2; exit 2; fi
case "${1:-}" in ""|--all) ;; *) echo "usage: ./verify.sh [--all]" >&2; exit 2 ;; esac
version=$(lean --version)
echo "$version"
if [[ $version != *611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9* ]]; then
    echo "Expected Lean 4.36.0, see lean-toolchain" >&2
    exit 1
fi
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 -I -S -B check.py
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work" LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1
for mod in UniverseSparseWitness Regions Separators Enumeration Minimum Example; do
    echo "Building $mod"
    lean -j1 -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean" | tee "$work/$mod.log"
done
for name in characterization exact_minimum; do
    grep -Fxq "'LevelTests.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/Minimum.log"
done
if [[ ${1:-} != --all ]]; then exit 0; fi
leanexport Example -- LevelTests.exact_minimum LevelTests.characterization \
    LevelTests.sharp_bound LevelTests.sparse_equivalence LevelTests.one_point \
    LevelTests.point_required LevelTests.eight > "$work/theorems.ndjson"
cd "$work"
python3 -I -S -B - <<'PY'
import hashlib, json
from pathlib import Path
src = Path("theorems.ndjson")
print("SHA256", hashlib.sha256(src.read_bytes()).hexdigest())
Path("Nanoda.json").write_text(json.dumps({
    "export_file_path": src.name, "num_threads": 1,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "unpermitted_axiom_hard_error": True, "nat_extension": True,
    "string_extension": True, "print_success_message": True, "pp_to_stdout": True
}))
PY
for cmd in leanchecker leanchecker-paranoid; do
    echo "$cmd"
    "$cmd" --silent --from-export theorems.ndjson
done
echo "nanoda_bin"
nanoda_bin Nanoda.json 2>&1 | tee nanoda.log
grep -Eq '^Checked [0-9]+ declarations with no errors$' nanoda.log
for ax in propext Classical.choice Quot.sound; do
    grep -Fq "axiom $ax" nanoda.log
done
echo "lean4lean"
lean4lean --import theorems.ndjson
for cmd in con-leche con-ron; do
    echo "$cmd"
    "$cmd" --verified --jobs=1 theorems.ndjson
done
echo "Verification completed"
