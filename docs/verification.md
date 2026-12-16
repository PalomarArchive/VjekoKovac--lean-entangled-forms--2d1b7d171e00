# Verification record

Checked locally on 16 December 2026 on Linux x86-64. The verified source files are identified by [SHA-256 hashes](../reports/sources.sha256). The manuscript used for comparison is identified in [the statement review](challenge-review.md). The manuscript itself is outside the distribution.

## Results

| Check | Result | Evidence |
| --- | --- | --- |
| Local build, including the independent specification | Passed in a separate build directory starting empty, with the remaining supporting modules added in a second pass and existing pinned dependencies reused | [Build](../reports/build.log) |
| Explicit axiom queries | 1,144 reports, including the twelve main declarations. Their union is `propext`, `Classical.choice`, `Quot.sound` | [Axioms](../reports/axioms.log) |
| Comparator on the twelve names in `comparator.json` | Passed in trusted-tree mode. The Lean kernel, NanoDa and con-ron accepted the exported solution. | [Comparator](../reports/comparator.log) |
| Comparator with process isolation | Blocked locally during Bubblewrap setup | [Local failure](../reports/sandbox-attempt.log) |
| Toolchain and workflow syntax | Lean 4.35.0, Lake 5.0.0-src+eb6cafb, actionlint 1.7.12 passed | [Versions, binary hashes and lint](../reports/versions.log) |
| Metadata | Validated against v0.4 using the published draft-07 schema | [Metadata check](../reports/metadata.log) |
| Hosted pipeline | Configured on push, pull request and manual dispatch. No hosted run verified. | [Workflow](../.github/workflows/lean.yml) |
| Registry | No preflight, submission, review or registration by Palomar | [Proposed metadata](../formalization.yaml) |

### What the checks mean

The independent specification contains twelve deliberate `sorry` placeholders, one per comparator statement. Lean reports these when that module is built. They are confined to [Challenge.lean](../Challenge.lean). Neither [Solution.lean](../Solution.lean) nor [Entangled.lean](../Entangled.lean) imports that file. No such placeholder supports the solution, including the four implications. The restricted estimates on simple functions or grids are explicit mathematical hypotheses of those implications. The general theorems are neither asserted nor counted as proved by these checks.

Comparator checked twelve declarations and their dependencies in the development checkout with three Lean threads. The con-ron log reports 55,894 accepted declarations. The independent clean build and axiom audit used two threads. The [source checks and examples](../reports/audit.log) include the results of the signature scan, report parser and three-edge tests. The umbrella library also checks supporting results, including the matrix, Gaussian and triangle calculations that are not required by those twelve proofs. The standalone axiom report covers the named declarations listed in [Axioms.lean](../Axioms.lean). Building and querying those declarations does not amount to separate external-kernel replay of every supporting module.

The checks establish no mathematical assertion outside the formal statements. The source guide is informal. The distinct AI reviews assess the translation and proof strategy. There has been no independent human review.

## Commands

With Elan on the path, run the following at the repository root.

```bash
export LEAN_NUM_THREADS=2
lean --version
lake --version
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
lake build Entangled Challenge Solution
lake build
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
lake env lean docs/examples/DyadicCases.lean
bash scripts/verify-comparator.sh comparator.json
```

The [cache log](../reports/cache.log) records the local cache check. The cache helper asks Mathlib for the transitive imports of this project. The recorded clean project build reused the populated package directories, with their revisions pinned in [lake-manifest.json](../lake-manifest.json). It did not download all dependencies afresh. After changing theorem declarations, regenerate the list with `python3 scripts/audit.py --write` and review the changes.

The Comparator script reads the toolchain path, adds the bundled NanoDa and con-ron checkers in a temporary configuration and runs `lake comparator --config` on that configuration. Only the three named foundational axioms are permitted. The repository JSON contains no custom external-kernel command. The first sandbox attempt failed on an absent mount point. After the empty mount points were created, Bubblewrap could not open a NETLINK_ROUTE socket for its loopback setup. A retry in local trusted-tree mode uses the toolchain's explicit `--inadvisably-no-sandbox` flag.

```bash
LOCAL_TRUSTED_TREE=1 bash scripts/verify-comparator.sh comparator.json
```

This last command describes the local run. Use the regular isolated command on a supported host. The warning in the log is material. The local run had no isolation against a malicious build or exporter. It did perform comparison and kernel replay. The workflow never selects the local exception. It uses Ubuntu 24.04, installs Bubblewrap and, where needed, adjusts the user-namespace setting on the ephemeral runner. A hosted run still needs confirmation.

During development, an earlier challenge with a different order of implicit typeclass arguments failed comparison. Matching the binder order and using explicit public imports resolved the discrepancy. The grid comparison also identified a mismatch between automatically named proofs attached to the real numeral 2. The two definitions now use an explicit cast from the natural number in both entry points. The resulting elaborated grid definitions agree. The successful log and [grid review](review-grids.md) refer to the twelve-entry specification.

## Exact bounds and proof reuse

* Real inequalities are proved symbolically. For instance `Entangled.Resolvent.weight_total_le` proves that the sum of absolute interpolation weights is at most $\cosh(\sqrt{2})$. The proof uses the Chebyshev identity, the inverse hyperbolic cosine and a quadratic bound. No sampled extremum or floating-point threshold is an input.
* `Entangled.Spectral.finite_change` proves the factor $4c$ for $c\ge1$ by a midpoint argument for real Gram factors. It uses the Hessian integral and trace remainder defined in the same file. This is a supporting result with its own hypotheses.
* The tactics `norm_num`, `positivity`, `linarith`, `nlinarith`, `ring`, `field_simp` and `omega` generate proof terms. The solution uses no `native_decide`, unproved custom axiom or native oracle. Python checks metadata and parses reports only.
* The principal imported results include Mathlib's `ENNReal.lintegral_prod_norm_pow_le`, `Measure.pi_eq`, `Measure.map_linearMap_addHaar_eq_smul_addHaar`, `MemLp.fun_prod`, `Lp.simpleFunc.denseRange`, `SchwartzMap.integral_norm_sq_fourier`, `SchwartzMap.denseRange_toLpCLM`, the spectral theorem for Hermitian matrices, Chebyshev polynomial formulas, line integration by parts via `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`, and `Lp.compMeasurePreservingₗᵢ`. Their source is [mathlib4 at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). See [NOTICE](../NOTICE) for script attribution.
