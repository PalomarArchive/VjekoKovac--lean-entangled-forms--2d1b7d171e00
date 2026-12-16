#!/usr/bin/env bash
# Fetch the transitive closure of the mathlib imports used by this checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t roots < <(awk '/^(public )?import Mathlib\./ {print $NF}' Challenge.lean Solution.lean Entangled/*.lean | LC_ALL=C sort -u)
test "${#roots[@]}" -gt 0
lake exe cache get "${roots[@]}"
