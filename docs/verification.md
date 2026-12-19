# Verification on 19 December 2026

[Solution.lean](../Solution.lean) proves `Entangled.continuous_graph_bound` for the continuous graph bound with jointly Lebesgue measurable evaluation. [Challenge.lean](../Challenge.lean) specifies the same continuous estimate using Mathlib alone. The auxiliary Gaussian bound is proved in [GraphConclusion.lean](../Entangled/GraphConclusion.lean). The [triangular Hilbert transform corollary](../README.md#the-triangular-hilbert-transform) is an informal application and has no separate Lean declaration.

## What was checked

| Check | Result | Record |
| --- | --- | --- |
| Versions, executable hashes and workflow syntax | Lean 4.35.0, Lake 5.0.0-src+eb6cafb, actionlint 1.7.12. Workflow and shell syntax checks passed. | [versions.log](../reports/versions.log) |
| Dependencies | All nine git revisions matched the Lake manifest. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. | [cache.log](../reports/cache.log) |
| Clean project build | Passed with all 354 library modules, the umbrella and both entry points. The sole warning was the specification placeholder. The default build also passed. | [build.log](../reports/build.log) |
| Elaborated statement | The solution type, definitions, graph estimate, outer measurability and main axiom report were printed without importing Challenge. | [statement.log](../reports/statement.log) |
| Source and axiom checks | 2,023 named queries. Their union is `propext`, `Classical.choice` and `Quot.sound`. The main theorem uses exactly those three. | [audit.log](../reports/audit.log) and [axioms.log](../reports/axioms.log) |
| Default sandboxed Comparator | Bubblewrap could not create the missing `/root` mount point on the read-only filesystem. The attempt exited before the comparison. | [sandbox-attempt.log](../reports/sandbox-attempt.log) |
| Local trusted-tree Comparator | The statement matched the reviewed Challenge. Lean, NanoDa and con-ron accepted the proof of the graph bound. Con-ron counted 63,937 declarations in verified mode. The comparison exited with status zero. | [comparator.log](../reports/comparator.log) |
| Metadata | Validated against v0.4. The declaration, solution file and permitted axioms agree with the Comparator configuration. | [metadata.log](../reports/metadata.log) |
| GitHub Actions | Configured on push, pull request and manual dispatch, with sandboxed Comparator. No hosted run was initiated here. | [lean.yml](../.github/workflows/lean.yml) |
| Palomar | No registry preflight, submission or registration was performed. | [formalization.yaml](../formalization.yaml) |

## Scope and trust

The sole `sorry` in Challenge is the deliberate specification placeholder. The library and Solution do not import Challenge. The project source check verifies the import structure, checks for forbidden tokens and compares the source headers. The [AI review record](review.md) identifies the separate statement and proof reviews. The machine comparison used the final statement whose SHA-256 begins `b47986da` and the final solution whose SHA-256 begins `06d88d57`. Full hashes appear in the version report.

The solution and every queried declaration use only the permitted standard axioms or a subset. The proof uses no custom axioms, admitted statements or native-execution assumptions. Arithmetic bounds are proved with Lean proof terms, including inequalities for the regularization, geometric series, matrix norms, interpolation nodes and the graph constants. The Python scripts organize checks and inspect output. No numerical experiment is used as a premise.

The local fallback explicitly disables Comparator's process isolation on the inspected checkout. Its warning is retained. The successful kernel checks concern the exported proof and its statement. They provide no assurance of sandbox isolation against a hostile build. The GitHub workflow invokes the sandboxed path and the script disallows trusted-tree mode on CI.

The exact scope of the axiom audit is the query list in [Axioms.lean](../Axioms.lean). It covers the main declaration and named public library theorems recognized by the source scanner. The independent kernels check the transitive proof dependencies of the main result. Extra library declarations outside that dependency closure are covered by the Lean build and applicable axiom queries.

## Documentation revision

The 359 tracked Lean files were compared with revision `a7e9f3a`. The 38 changed files differed only in comments. The remaining 321 were byte-identical. The clean build and main Comparator run were repeated with the edited files. The dependency archives and toolchain were reused.

The README was parsed as GitHub-flavoured Markdown with Pandoc 3.1.11.1. Its 25 display and 166 inline expressions passed a local KaTeX 0.16.47 rendering check. Links to files and section anchors were checked against this checkout. Rendering on the hosted GitHub page has not been inspected.

## Reproduction and local commands

The normal CI dependency step is `bash scripts/cache.sh`. The local verification used download-only public dependency archives identified by the pinned Mathlib source hashes. A full public hash list independent of project imports was used. All 9,031 archives were present and unpacked. The local acquisition helpers, dependency checkouts and binaries are outside the bundle. [cache.log](../reports/cache.log) records the manifest checks, helper hashes, download summary and archive count. The dependency check is separate from proof verification.

The final build ran in a second working directory with an initially empty project build directory. This shared only the pinned dependency packages and their build caches. Project Lean sources, Lake files, toolchain pin and Comparator configuration were compared byte for byte with the working tree. The following commands correspond to the final build and audits. The committed logs add command headers and exit codes to the captured output.

```bash
python3 scripts/check-revisions.py
export LEAN_NUM_THREADS=5
lake build Entangled Challenge Solution
lake build
lake env lean Axioms.lean > axioms.log
python3 scripts/check-entrypoints.py
python3 scripts/audit.py --log axioms.log
```

The explicit statement report and comparison ran with two Lean threads. The fallback in the last line is appropriate only for a trusted local checkout.

```bash
export LEAN_NUM_THREADS=2
lake env lean scripts/statement.lean
bash scripts/verify-comparator.sh comparator.json
env LOCAL_TRUSTED_TREE=1 bash scripts/verify-comparator.sh comparator.json
```

The [v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) was saved as `../v0.4.json`. Python used PyYAML and jsonschema. Metadata, workflow and checksum checks used the following commands.

```bash
python3 scripts/check-metadata.py ../v0.4.json
../actionlint .github/workflows/lean.yml
bash -n scripts/verify-comparator.sh
bash -n scripts/cache.sh
sha256sum --quiet -c reports/sources.sha256
```

The checksum list covers tracked files outside `reports/`. The Git commit identifies the complete tree including verification records.

### Earlier checks retained for reference

[section43.log](../reports/section43.log) records the separate three-kernel replay of 325 public `Move` theorems at revision `2d0bb37`. [section62.log](../reports/section62.log) records 555 public `Plane` theorems and [window.log](../reports/window.log) records the supplementary window-module checks at revision `e468e8b`. These are historical records. Some module comments have since changed. The main Comparator log above is the new run on the unconditional statement.
