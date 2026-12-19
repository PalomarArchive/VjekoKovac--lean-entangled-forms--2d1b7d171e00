#!/usr/bin/env bash
# Optional proof replay of the public Move* theorems on a trusted checkout.
# This optional replay is separate from the comparison for the continuous graph bound.
# Primitive and quotient roots follow Lean 4.35.0, Lake/CLI/Check.lean.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix=$(lean --print-prefix)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 scripts/audit.py
lake build Entangled
mapfile -t roots < <(awk '
  /^-- / { take = ($2 ~ /^Entangled\/Move[^/]+\.lean$/) }
  take && /^#print axioms / { print $3 }
' Axioms.lean)
test "${#roots[@]}" -gt 0
echo "Exporting ${#roots[@]} public §4.3 proofs listed in Axioms.lean"
lake env "$prefix/bin/leanexport" Entangled -- Quot Quot.mk Quot.lift Quot.ind \
  "${roots[@]}" propext Classical.choice Quot.sound \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land \
  Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List \
  eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam \
  > "$work/motion.ndjson"
python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys
wd = Path(sys.argv[1])
config = {
    "use_stdin": False,
    "export_file_path": str(wd / "motion.ndjson"),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 2,
    "nat_extension": True,
    "string_extension": True,
}
(wd / "nanoda.json").write_text(json.dumps(config))
PY
echo 'Running con-ron in verified mode'
"$prefix/bin/con-ron" --verified --jobs=2 "$work/motion.ndjson"
echo 'Running NanoDa with unpermitted_axiom_hard_error enabled'
"$prefix/bin/nanoda_bin" "$work/nanoda.json"
echo 'NanoDa exited successfully'
echo 'Running the Lean kernel on the same export'
"$prefix/bin/leanchecker" --from-export "$work/motion.ndjson"
echo 'All three kernels accepted the §4.3 export'
