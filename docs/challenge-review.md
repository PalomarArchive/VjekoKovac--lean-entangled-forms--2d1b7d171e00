# Independent AI review of the six Comparator statements

> This report covers the first commit, `68a7028`. For the expanded results, see the [new statement review](review-challenge-v2.md), [dyadic review](review-dyadic-v2.md), [continuous review](review-continuous-v2.md) and [finite grid review](review-grids.md).

Reviewed on 16 December 2026 by a separate Codex AI agent. The reviewer worked on the supporting matrix estimates. The reviewer did not write the six statements, their definitions or their solution proofs. The matrix module is outside the solution's import closure. This review records a mathematical and source-code comparison. It is not human certification.

**Finding.** The six statements give four unconditional estimates and two conditional reductions. Neither general inequality in §1 is proved by this collection. The displayed hypotheses in each of the last two statements contain the central remaining uniform estimate.

## Source and correspondence

I compared the statements with the supplied manuscript by Vjekoslav Kovač, especially the graph and input conventions, (1.1)–(1.7), the single-scale Hölder argument and the support estimate (2.1). I inspected the definitions in both the specification and the solution's dependencies, then followed each of the six proof terms to its underlying declaration.

| Entry point | Scope verified in the statement | Limitation or distinction |
| --- | --- | --- |
| `dyadic_two_edges` | Every simple graph with exactly two edges, both exponents 2. Arbitrary integer $q\ge2$, allowed selections, complex child values, conditional digit laws and complex $L^2$ inputs. The bound has constant 1 and includes the root and every later generation. | The two possibilities are a matching and two edges sharing a vertex. There is no triangle and no off-diagonal exponent pair. |
| `dyadic_depth` | All graphs and all exponents satisfying (1.2). The bound is $N$ times the norm product for levels $0,\ldots,N-1$. Taking $N=n+1$ matches the paper's initial truncation. | No `Selected` premise is needed. The `Signs` assumptions are retained. The bound grows with depth, and $N=0$ gives the empty sum. |
| `continuous_window` | All graphs, (1.2), edgewise nonzero determinants, the full vertex product, centers in the whole plane, and scales $a<T\le b$ with $0<a\le b$. The finite factor multiplies the norm product and $\log(b/a)$. | The factor depends on a finite seminorm bound. The logarithm precludes uniform exhaustion. The premise omits selection, cancellation and joint measurability. Outside the measurable setting the two outer integrals have Lean's nonnegative lower-integral meaning. |
| `continuous_two_edges` | The two disjoint edges both see the ordered center $(z_1,z_2)$. The factors are fixed planar Schwartz functions of total integral zero. The statement supplies a product kernel and covers all positive scales and arbitrary complex $L^2$ inputs. | The constant may depend on the chosen factors. No uniformity over arbitrary kernel families is asserted. Planar mean zero is weaker than cancellation in a fixed coordinate. |
| `dyadic_from_restricted` | For fixed $G,q,p$, a uniform indicator-dominated estimate for simple inputs implies `TheoremOne G q p`. Its conclusion retains the full dependence on $G,q,p$ allowed by (1.4). | The assumption `RestrictedDyadic` must hold for all depths, selections, laws, signs and support sets, with fixed $A\ge0$ and $C>0$. |
| `continuous_from_restricted` | For fixed $G,L,p$ satisfying (1.5) and (1.2), the hypothesis first selects an order $d$ and exponent $C>0$, then for each $B\ge0$ an amplitude $A\ge0$, uniformly over selections, families and windows. It implies `TheoremTwo G L p`. | `ContinuousReduction.Restricted` concerns the actual kernel family of (1.7). A bound for the intermediate Gaussian model would still need to be transferred to that family. |

## Checks on definitions and quantifiers

* The graph records ordered endpoints for function evaluation, while distinctness and injectivity on unordered pairs exclude loops and duplicate edges. Incidence excludes isolated vertices. The extra `[Nonempty E]` in the reductions is automatic from the requirement of at least two edges. The real exponents are finite. The reciprocal sum is an equality.
* New digit vectors go at the head of the path. Looking up the old interval in the tail puts the newest digit at the correct subdivision. The law is on the full vector, with constraints on each edge marginal. Conditional probabilities enter the sum over descendants. Only independent normalized interval measures enter each local average. In particular a common sign or a globally independent digit law is not imposed.
* The guarded cost is infinite for a nonintegrable local integrand, preventing a spurious zero bound. Its absolute value encloses the local integral. In the continuous formula the scaling is $T^{-\lvert V\rvert}$ inside and $dT/T$ outside. The finite window bound uses $d=\lvert V\rvert+1$ and the integrable envelope $2^d(1+\|v\|)^{-d}$. The determinant weights are $\prod_e|\det(L_i,L_j)|^{-1/p_e}$. The zero-length window $a=b$ has zero cost.
* For the disjoint pair, a selected set must meet both edges. For nonzero factors, fixing the opposing factor at a nonzero value and integrating a selected coordinate gives a vanishing marginal. Fubini gives total mean zero. The reverse implication need not hold. For example, with $g(t)=e^{-t^2}$ and $h(t)=t e^{-t^2}$, the planar function $h(x)g(y)+g(x)h(y)$ has total mean zero and both one-coordinate marginals are nonzero functions. This example is a mathematical check of the distinction. The zero-product case is trivial even when the unused factor has nonzero mean.
* Both restricted hypotheses use $m(\log(4M/m))^C$ with $m$ and $M$ the least and greatest support measures. This is $n_0H^C$ in (2.1). Support sets must have positive finite measure, and the inputs can be arbitrary complex measurable simple functions of modulus at most one supported there. Establishing estimates only on the preliminary finite rectangular grids would still require an approximation argument. The real-valued dyadic `charge` uses an unguarded integral in this premise, where boundedness on each probability box ensures integrability.
* The reduction proofs use real multilinearity of the complex-valued inputs. The dyadic proof chooses phases before interpolating. The continuous proof places the truncation in an $L^1$ output, then exhausts the scales and uses a seminorm order at least $\lvert V\rvert+1$. The finite-stage losses serve for continuity of each individual operator. They do not appear in the uniform hypotheses.

## Cross-checks and evidence

A source comparison matched all six explicit theorem headers byte for byte after stripping exterior whitespace. I also compared the 47 support declarations in the specification with their solution counterparts. I compared separate `pp.all` dumps from Lean, using `#check` for the six theorems and `#print` for the 47 support declarations. The six types matched. The sole difference in the printed supporting declarations was the bound variable name `I` versus `E` in `restrictedCost`. This comparison is syntactic. The independent Lean check below tests elaboration against the solution. Comparator's kernel comparison is a separate check documented with the repository's verification reports.

The source-level import traversal from `Solution` visited 33 local modules including `Solution` in the reviewed snapshot. It did not reach `Challenge`. I found no proof holes, custom axioms or native-decision invocations in that traversal. The six placeholder proofs in the specification are isolated from the proofs under test.

For an independent check I imported only `Solution`, reused each challenge signature as an anonymous example, and applied the corresponding solution theorem to its displayed arguments. All six examples elaborated. I also queried the axioms of each solution theorem. The following commands reproduce this extra check from the repository directory after building the solution.

```sh
set -eu
lake env lean --version
python3 - <<'PY' | lake env lean --stdin
from pathlib import Path
import json
s = Path("Challenge.lean").read_text()
t = Path("Solution.lean").read_text()
args = {
    'dyadic_two_edges': 'G hcard hq P hP w hw σ hs F hF',
    'dyadic_depth': 'G hq p hp w hw P σ hs F hF N',
    'continuous_window': 'G L ht p hp F hF φ B hc a b ha hab',
    'continuous_two_edges': 'ψ χ hψ hχ',
    'dyadic_from_restricted': 'G q p A C hA hC h',
    'continuous_from_restricted': 'G L p h',
}
names = json.loads(Path("comparator.json").read_text())["theorem_names"]
assert names == ["Entangled." + n for n in args]
print("""import Solution
noncomputable section
namespace Entangled
open MeasureTheory Set SchwartzMap
open scoped ENNReal
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}""")
for n, a in args.items():
    def sig(src):
        return src.split("theorem " + n, 1)[1].split(":=", 1)[0].strip()
    assert sig(s) == sig(t)
    if n == 'continuous_window':
        print('omit [DecidableEq V] in')
    print("example " + sig(s) + " := by exact " + n + " " + a)
    print("#print axioms " + n)
print("end Entangled")
PY
```

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
'Entangled.dyadic_two_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.dyadic_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.continuous_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.continuous_two_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.dyadic_from_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.continuous_from_restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The following SHA-256 values identify the files used in this review.

| File | SHA-256 |
| --- | --- |
| `entangled_forms.tex` | `a650391101b3a861d60a1b2f37695ec54c01dae95a7aae7e18970a1869b1438f` |
| `Challenge.lean` | `b0d21f474aa7b85705e0bea62d9921794b0c2253dd259b1082d20f6e3334af8e` |
| `Solution.lean` | `ce46712ce14de584a1db31ecd1376d7509255421ed2239981d1dc44ae5bc16d5` |
