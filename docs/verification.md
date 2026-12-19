# Verification on 19 December 2026

**Verified entry point** — [Solution.lean](../Solution.lean) proves `Entangled.continuous_from_gaussian`. The implication gives the continuous conclusion of Theorem 2 assuming `ContinuousGrid.GaussianBound` under transversality and the open Hölder conditions. The Gaussian graph bound remains open. The [§6.2 vertex estimates](../blueprints/section62.md) have separate proofs with no Gaussian graph premise.

| Check | Result | Record |
| --- | --- | --- |
| Versions, binary hashes and workflow syntax | Lean 4.35.0, Lake 5.0.0-src+eb6cafb, actionlint 1.7.12. Workflow syntax passed. | [versions.log](../reports/versions.log) |
| Dependencies | All nine manifest revisions matched, including mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. | [cache.log](../reports/cache.log) |
| Project build | All 312 library modules, umbrella, Challenge and Solution built. The only final warning is the specification placeholder. | [build.log](../reports/build.log) |
| Declaration and axiom checks | 1,844 named queries. Their union is `propext`, `Classical.choice` and `Quot.sound`. | [audit.log](../reports/audit.log) and [axioms.log](../reports/axioms.log) |
| Sandboxed Comparator | Bubblewrap could not create `/root` on this read-only filesystem. | [sandbox-attempt.log](../reports/sandbox-attempt.log) |
| Local trusted-tree Comparator | The conditional statement matched. Lean, NanoDa and con-ron accepted the proof. In verified mode con-ron counted 54,795 declarations. | [comparator.log](../reports/comparator.log) |
| §4.3 proof replay | Previous revision `2d0bb37`. All three kernels accepted 325 theorem roots. The corresponding `Move` modules are unchanged. | [section43.log](../reports/section43.log) |
| §6.2 proof replay | All three kernels accepted the export of 555 public `Plane` theorems. In verified mode con-ron counted 59,416 declarations with dependencies. | [section62.log](../reports/section62.log) |
| Joint measurability and real integrals | The additional `WindowEntries`, `WindowHessian` and `WindowVertex` declarations passed the Lean build, axiom checks and Lean kernel replay from their imports. | [window.log](../reports/window.log) |
| Metadata | Validated against v0.4. The declaration and permitted axioms agree with the Comparator configuration. | [metadata.log](../reports/metadata.log) |
| GitHub Actions | The workflow runs on push, pull request or manual dispatch and requires sandboxed Comparator. No hosted run was initiated. | [lean.yml](../.github/workflows/lean.yml) |
| Palomar | No preflight, submission or registration. | [formalization.yaml](../formalization.yaml) |

## Scope of the checks

The [independent specification](../Challenge.lean) imports only Mathlib. Its single placeholder declares the statement to be compared. Neither the library nor Solution imports it. The [AI review record](review.md) identifies the statement review and the checks of the proof and normalization. No numerical experiment supplies a premise. Bounds on constants, matrix inequalities, node counts and interpolation weights use Lean proof terms. No project proof uses native execution as a source of mathematical facts.

The entry points, their transitive imports and the Comparator configuration are unchanged from the previous revision. Comparator was rerun on this checkout. Only the single implication was compared to Challenge. The local fallback disables process isolation and reports that warning. This checks an inspected local checkout and gives no protection against hostile build scripts. CI requires isolation.

The §6.2 heat and vertex proofs lie outside the implication's dependency closure. The separate [replay script](../scripts/replay-section62.sh) takes the exact roots from the `Plane` headings in [Axioms.lean](../Axioms.lean). It uses the primitive and quotient roots in Lean 4.35.0's `Lake/CLI/Check.lean`, exports dependencies, runs con-ron in verified mode and runs NanoDa with a hard error for any axiom outside the three-name list. Lean's default kernel reads the same export. These are proof checks. There was no second Comparator specification for the vertex estimates. The three additional `Window` modules were checked separately after this export.

## Commands and build environment

The normal GitHub dependency step is `bash scripts/cache.sh`. Local automatic approval review blocked the project cache command over potential uploads. The dependency installation here used public source hashes from the pinned Mathlib checkout and download-only HTTP GET requests for published dependency archives. The hash list was independent of the project's imports. It contained 9,031 entries. The local helper scripts and public dependencies are outside the bundle. [cache.log](../reports/cache.log) records the manifest checks, helper hashes, download summary and archive count. The Python warning concerns the spelling of a regular expression in the temporary downloader. The checks of archive presence and git revisions are separate from mathematical proof verification.

The final build ran in a second working directory sharing the pinned packages. That directory started without project build artifacts. After the first pass, the remaining modules and final edits were synchronized and Lake rebuilt changed targets. The recorded commands show the final incremental run with three Lean threads, followed by a repeat in the working tree with two. The two Lean source trees and their Lake files were compared byte for byte. The audit parses named public declarations in the project's source style. Its precise scope is the committed query list. The logs include command headers and exit codes.

```bash
export LEAN_NUM_THREADS=3
python3 scripts/check-revisions.py
lake build Entangled Challenge Solution
lake build
lake env lean Axioms.lean > reports/axioms.log
python3 scripts/check-entrypoints.py
python3 scripts/audit.py --log reports/axioms.log
```

The following commands ran with two Lean threads. The second Comparator command was used locally after the first failed. The export and module checks use the trusted working tree.

```bash
export LEAN_NUM_THREADS=2
bash scripts/verify-comparator.sh comparator.json
env LOCAL_TRUSTED_TREE=1 bash scripts/verify-comparator.sh comparator.json
bash scripts/replay-section62.sh
lake env leanchecker -v Entangled.WindowHessian
lake env leanchecker -v Entangled.WindowEntries
lake env leanchecker -v Entangled.WindowVertex
```

The [v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json) was saved as `../v0.4.json`. Python used PyYAML and jsonschema. Metadata and workflow checks used the following commands.

```bash
python3 scripts/check-metadata.py ../v0.4.json
../actionlint .github/workflows/lean.yml
sha256sum --quiet -c reports/sources.sha256
```

The checksum list covers all tracked files outside `reports/`. The Git commit identifies the complete tree including verification records. The supplied manuscript is identified by its hash in [review.md](review.md) and is outside this distribution.
