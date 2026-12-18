# Verification on 18 December 2026

**Verified entry point** — `Entangled.continuous_from_gaussian` in [Solution.lean](../Solution.lean). This proves the implication from `ContinuousGrid.GaussianBound` to the full continuous conclusion under the graph, transversality and Hölder assumptions. The hypothesis itself remains open. See [the proof guide](../blueprints/proof.md) for its exact scope.

| Check | Result | Record |
| --- | --- | --- |
| Versions, binary hashes and workflow syntax | Lean 4.35.0, Lake 5.0.0-src+eb6cafb, actionlint 1.7.12. Workflow syntax passed. | [versions.log](../reports/versions.log) |
| Dependencies | Pinned mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and the other eight manifest revisions. Mathlib cache reused. | [cache.log](../reports/cache.log) |
| Project build | Passed with an initially empty project build directory. The sole warning is the specification placeholder in Challenge. | [build.log](../reports/build.log) |
| Declaration and axiom checks | One entry point. The 949 named queries returned a union of `propext`, `Classical.choice` and `Quot.sound`. | [audit.log](../reports/audit.log) and [axioms.log](../reports/axioms.log) |
| Comparator with process isolation | Failed at Bubblewrap setup because the environment's root filesystem is read-only. | [sandbox-attempt.log](../reports/sandbox-attempt.log) |
| Local trusted-tree Comparator | Passed for the single implication. Lean, NanoDa and con-ron accepted the exported solution. The latter reports 54,795 declarations. | [comparator.log](../reports/comparator.log) |
| Metadata | Validated against v0.4 and cross-checked against the Comparator name and allowed axioms. | [metadata.log](../reports/metadata.log) |
| GitHub Actions | Configured on push, pull request and manual dispatch, including sandboxed Comparator. A hosted run was not performed. | [lean.yml](../.github/workflows/lean.yml) |
| Palomar | No preflight, submission or registration. | [formalization.yaml](../formalization.yaml) |

[Challenge.lean](../Challenge.lean) imports only Mathlib. Its single specification placeholder is excluded from all solution proofs. The library and Solution have no imports from Challenge. The statement comparison used the final versions of the two entry points and their dependencies. The final clean library build also included supporting Gaussian and graph results outside that proof's dependency closure. The independent kernels replayed the exported proof, without a separate external replay of every supporting declaration.

The local fallback explicitly disables Comparator's process sandbox. Its warning is retained in the log. This provides a kernel replay for the inspected local tree, with no claim of isolation against hostile build scripts. The workflow retains mandatory sandboxing. The scripts do not select local trusted-tree mode on CI.

## Commands

With the pinned toolchain active and the manifest dependencies available, the final project checks ran as follows. The project build directory was set aside before the build. The pinned dependencies and their compiled caches were retained.

```bash
export LEAN_NUM_THREADS=4
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
lake build Entangled Challenge Solution
lake build
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
```

The source audit matches public theorem names in the local declaration style. The explicit list in [Axioms.lean](../Axioms.lean) defines exactly what was queried. The parser ignores nested block comments. The report files include command headers and exit codes.

The comparison used three Lean threads. The first command below attempted a sandboxed replay and the second ran on this inspected local tree after the isolation failure.

```bash
export LEAN_NUM_THREADS=3
bash scripts/verify-comparator.sh comparator.json
env LOCAL_TRUSTED_TREE=1 bash scripts/verify-comparator.sh comparator.json
```

For the metadata and workflow checks, the published [v0.4 JSON schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) was saved as `../v0.4.json`. Python used PyYAML and jsonschema. The schema digest is recorded with the results.

```bash
python3 scripts/check-metadata.py ../v0.4.json
../actionlint .github/workflows/lean.yml
sha256sum --quiet -c reports/sources.sha256
```

The checksum list covers the tracked files outside `reports/`. Use the Git commit to identify the complete tree including verification records. The supplied manuscript is identified by its hash in [review.md](review.md) and is outside this distribution.
