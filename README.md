# Entangled singular integral forms associated with undirected graphs

**Partial Lean 4 formalization.** Theorem 1 is proved for every finite star and matching throughout the open Hölder range. Theorem 2 is proved for every two-edge graph at $(2,2)$, with general kernels. Both arbitrary-graph conclusions remain open in this repository. For each one, the development proves that a restricted estimate on finite tables suffices.

**Formalization author** · Vjekoslav Kovač

**Source** · Vjekoslav Kovač, *Entangled singular integral forms associated with undirected graphs*, manuscript dated 16 December 2026. [Proof guide](blueprints/proof.md) · [Coverage and remaining work](docs/coverage.md) · [Verification](docs/verification.md) · [Publication](docs/publication.md)

## Main results

For a finite simple undirected graph with at least two edges and no isolated vertices, put
$H(x)=\prod_{e=ij}F_e(x_i,x_j)$.
The inputs are complex, $1<p_e<\infty$ and $\sum_e1/p_e=1$.
The selection condition is $P\nsubseteq e$ for every edge.
The two complete target propositions appear in [Targets.lean](Entangled/Targets.lean) as
`TheoremOne` and `TheoremTwo`. Each row below refers to a theorem in
[Solution.lean](Solution.lean) in the namespace `Entangled`.

| Declaration | What the proof establishes |
| --- | --- |
| `dyadic_all_stars` | All levels and exponents, any number of edges sharing a vertex. At least two leaves are selected. |
| `dyadic_all_matchings` | All levels and exponents, any number of pairwise disjoint edges. At least two edges meet the selection. |
| `dyadic_two_exponents` | Any two-edge graph and every admissible exponent pair. |
| `continuous_two_general` | Any two-edge graph at $(2,2)$, all transverse forms, all admissible kernels, all positive scales. |
| `dyadic_two_edges` | All levels, every graph with two edges, $p=(2,2)$, constant one. The tree law may depend on the entire current box. |
| `dyadic_depth` | Any graph and all the stated exponents. Levels $0,\ldots,n-1$ cost at most $n\prod_e\lVert F_e\rVert_{p_e}$. |
| `continuous_window` | Any graph, all the stated exponents, transverse forms and the finite kernel bounds described below. Scales $a<T\le b$ incur a factor $\log(b/a)$. |
| `continuous_two_edges` | All positive scales and arbitrary $L^2$ inputs for two disjoint edges with the same center, with fixed planar mean-zero Schwartz factors. |
| `dyadic_from_restricted` | A uniform restricted bound for the dyadic graph forms on simple inputs implies Theorem 1. |
| `continuous_from_restricted` | A uniform restricted bound for the continuous graph forms on simple inputs implies Theorem 2. |
| `dyadic_from_grids` | A uniform bound for finite complex tables on $q$-adic squares implies Theorem 1. |
| `continuous_from_grids` | A uniform bound for zero-extended tables on subdivided bounded squares implies Theorem 2. |

### Dyadic model

For integer $q\ge2$, each interval has $q$ half-open children. The conditional law of the digit vector at each box gives every ordered digit pair on each edge mass $q^{-2}$. The root has mass one. The local average is independent uniform integration within the box. Each selected vertex has a complex multiplier constant on children, bounded by one and of mean zero. The other multipliers equal one. For **any two edges**, adjacent or disjoint, the checked bound is

$$
\sum_Q \pi(Q)\left|\mathbb E_Q H(x)\prod_i\sigma_{i,Q}(x_i)\right|
\leq \prod_{e\in E}\lVert F_e\rVert_{L^2([0,1)^2)}.
$$

For a star or a matching with any number of edges, the right side can be replaced by $C(G,q,\vec p)\prod_e\lVert F_e\rVert_{p_e}$. The proof uses a scalar potential and a running maximum. Conditioning on the central coordinate reduces the star to a family of scalar product estimates. The separate constant-one argument uses a quadratic potential. The proof treats the path and matching separately and transports the estimate through all choices of endpoint order.

### Continuous model

Write $N=|V|$, $\Delta_e=\det(L_i,L_j)\ne0$ for $e=ij$ and

$$
D(I)=\int_I\int_{\mathbb R^2}\left|
\int_{\mathbb R^V}H(x)T^{-N}\varphi_{z,T}((x-Lz)/T)\,dx
\right|\,dz\,\frac{dT}{T}.
$$

If the Schwartz seminorms with both indices at most $N+1$ are bounded by $B\ge0$, the finite-window estimate is

$$
D((a,b])\leq B\log(b/a)
\left(\int_{\mathbb R^V}\left(\frac{2}{1+\lVert v\rVert_\infty}\right)^{N+1}\,dv\right)
\prod_{e\in E}|\Delta_e|^{-1/p_e}\lVert F_e\rVert_{L^{p_e}(\mathbb R^2)}.
$$

The proof needs only the seminorms $(0,0)$ and $(N+1,0)$. For the paper's jointly measurable families the integrals have their ordinary Lebesgue interpretation. The Lean bound also makes sense for the lower integrals without this measurability premise.

For **any graph with two edges**, assume that the family is jointly measurable, uniformly Schwartz and has integral zero separately in each selected coordinate with all others fixed. If both seminorm indices up to $N+3$ are controlled by $B$, then

$$
D((0,\infty))\le C(G,L,B)\lVert F_e\rVert_2\lVert F_f\rVert_2.
$$

The proof integrates by parts on a selected leaf of each edge, and uses an odd exponential wavelet estimate on each input. The two edges can have different center maps, and the kernels may vary jointly with center and scale. See the [proof of these special cases](docs/all-scales.md).

A separate result uses a different cancellation hypothesis. Let both ordered edges see $(z_1,z_2)$ and take the fixed kernel $\psi(v_e)\chi(v_f)$. Each planar Schwartz factor has integral zero. Then

$$
D((0,\infty))\le C(\psi,\chi)\lVert F_e\rVert_2\lVert F_f\rVert_2.
$$

The proof uses Plancherel, an estimate along each frequency ray, Cauchy–Schwarz and Schwartz density. The paper's separate coordinate cancellations imply the two planar conditions for nonzero factors. The converse fails in general. [PairCancellation.lean](Entangled/PairCancellation.lean) records the implication and constructs an admissible product for factors cancelling in their first coordinates.

### What the reductions require

Both proofs reduce the general results to estimates by $A m(\log(4M/m))^C$ on measurable simple inputs dominated by indicators. Here $m$ and $M$ are the smallest and largest support areas. The bound must be uniform in the truncation and the admissible data, with the allowed dependence on a finite seminorm bound in the continuous case. Testing just tables on $q^k\times q^k$ cells for depths $n\le k$ suffices in the dyadic case. In the continuous case it suffices to test tables on $2^k\times 2^k$ subdivisions of $[-j,j)^2$ for all positive integers $j$, with zero extension. **The uniform estimates for these tests remain open.** See [GridExterior.lean](Entangled/GridExterior.lean) for the dyadic reduction to row energies, exterior star estimates and incident triangles, and [ContinuousCells.lean](Entangled/ContinuousCells.lean) for the finite expansion inside the continuous form.

The [coverage table](docs/coverage.md) distinguishes the supporting matrix, singular-value, Gaussian and summation results from the outstanding steps. It also explains the exact hypotheses needed by the alternative Gaussian reduction in [Transfer.lean](Entangled/Transfer.lean).

## Reproduce the checks

Use Lean 4.35.0 through Elan. The manifest pins Mathlib and its transitive dependencies.

```bash
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
lake build Entangled Challenge Solution
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
bash scripts/verify-comparator.sh comparator.json
```

The last command expects Linux with working Bubblewrap. [Challenge.lean](Challenge.lean) imports only Mathlib and contains twelve specification placeholders. The solution does not import it. The default `lake build` builds the proof library and solution. There are no proof holes in their sources. The [axiom reports](reports/axioms.log) cover 1,144 declarations, including all twelve Comparator statements. The [audit log](reports/audit.log) also records a separate check of the [dyadic examples](docs/examples/DyadicCases.lean).

The recorded local [Comparator run](reports/comparator.log) used the trusted-tree option because the execution host blocked Bubblewrap's network namespace setup. Lean, NanoDa and con-ron accepted the exported solution. An isolated run remains to be confirmed. The [Lean build workflow](.github/workflows/lean.yml) requests it on every push, on pull requests and on manual dispatch. This checkout includes no evidence of a hosted run or registry submission.

## Authorship and review

The manuscript reports that **ChatGPT-6.3 Astra** produced its mathematical proofs. **GPT-6 (Codex)** wrote this Lean development and documentation. Separate AI agents reviewed [the original statements](docs/challenge-review.md), [the additional all-scale statements](docs/review-challenge-v2.md), [the grid reductions](docs/review-grids.md), [dyadic proofs](docs/review-dyadic-v2.md) [continuous proofs](docs/review-continuous-v2.md) and [the general graph reduction](docs/review-graph.md). No human review is claimed.

The repository uses [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for reuse and [formalization.yaml](formalization.yaml) for structured metadata. The organizational model is [lean-dfr](https://github.com/roos-j/lean-dfr) and its [Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-10-21-000004&version=1).
