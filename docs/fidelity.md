# Independent AI review of the target statements

> This report covers the first commit, `68a7028`. For the expanded results, see the [new statement review](review-challenge-v2.md), [dyadic review](review-dyadic-v2.md), [continuous review](review-continuous-v2.md) and [finite grid review](review-grids.md).

**Reviewer and scope.** A separate Codex AI agent compared the 16 December 2026 manuscript by Vjekoslav Kovač, lines 53–219, with the definitions in `Entangled/Targets.lean`, `Common.lean`, `Interval.lean` and `Boxes.lean`. The reviewer wrote the mathematical blueprint, without authorship of these Lean definitions. This is a source comparison by AI. It provides neither a human endorsement nor a proof of either estimate.

## Shared hypotheses

* `Graph` uses finite edge indices and an ordered pair of endpoints per index. Distinct ends rule out loops. Injectivity into two-element **sets** excludes repetitions in either order. The incidence condition excludes isolated vertices, and `many` requires at least two edges. The target context has finite vertices. Using a decidable equality on this finite type imposes no mathematical restriction.
* `Selected` negates containment of $P$ separately in each pair, as in (1.1). `Holder` takes real $p_e>1$ and requires the exact reciprocal sum one, as in (1.2). Finiteness of the exponents follows from the real type. The inputs have domain $\mathbb R\times\mathbb R$ and range $\mathbb C$. `Inputs` uses `MemLp`, which includes almost-everywhere strong measurability and finiteness of the extended norm. `normProduct` uses the same exponents and measure as `Inputs`.
* `graphProduct` multiplies one function per edge in the supplied order of endpoints. Each absolute value is taken after integrating the product locally. `absIntegral` returns infinity if that integrand is nonintegrable. This prevents a default zero value of a Bochner integral from making the estimate vacuous. An upper bound by a finite real constant times the norm product forces a finite outer cost. No coefficient or positivity restriction is placed on the inputs.

## Theorem 1

| Source condition | Lean reading |
| --- | --- |
| Root, generations, equal half-open subdivisions | `Path` stores the newest digit first. `width` divides by $q$ and `base` adds the digit times the new width. The empty path has width one and base zero. |
| Law (1.3) | `Law` requires nonnegative real weights summing to one on full digit vectors at each path. Summation over every fixed pair of edge digits gives $1/q^2$. No independence across all vertices or across generations is imposed. |
| Multipliers | `Signs` bounds each complex value by one in modulus, imposes vanishing sum over the $q$ equal children at selected vertices and requires one elsewhere. `digitFn` is the extension by zero off the parent interval. |
| Independent average | `boxMeasure` is the product of normalized restricted interval measures. `boxCost` contains no transition law. `square` is the product of two unit cells, so the input measure is Lebesgue measure on $[0,1)^2$. Values outside the square are immaterial. |
| Sum in (1.4) | `average` recursively weights a child by its conditional probability, accumulating the product along a path. `dyadic` sums the nonnegative costs over all natural depths starting at zero. Thus the empty path contributes with weight one. |
| Uniformity | `TheoremOne` has parameters $G,q,\vec p$. After $q\ge2$ and (1.2), the finite nonnegative constant precedes $P$, all laws, all signs and all inputs. |

A zero-weight path contributes zero in the extended sum. Independently of its weight, each local integrand is absolutely integrable mathematically by Hölder since all local edge marginals have bounded density on the square.

## Theorem 2

Write $N=|V|$.

| Source condition | Lean reading |
| --- | --- |
| (1.5) | `Forms` uses real linear functionals on the plane. `edgeMap` pairs two forms in edge order. `Transverse` checks its determinant separately on each edge. Nonadjacent forms may coincide. |
| Kernels | `Family` takes values in the complex Schwartz space on the finite real product. The scale argument is real, with measurability, bounds and cancellation imposed only at positive scales. `Admissible` requires all uniform seminorm bounds, allowing a different bound for each pair of orders. |
| (1.6) | `Function.update` varies exactly one coordinate for each selected index and every fixed configuration of the others. The integral is over the real line. These sections are integrable since a Schwartz function decays at least quadratically in that coordinate. No product decomposition is assumed. |
| (1.7) | `localForm` uses $T^{-N}$ and evaluates the kernel at $(x-Lz)/T$. The inner integral uses product Lebesgue measure in $x$. `scaleCost` integrates the local modulus over the entire plane in $z$. `continuousCost` then uses $T^{-1}$ times Lebesgue measure on $(0,\infty)$. |
| Constant | `TheoremTwo` chooses a natural order $d$ from $G,L,\vec p$ and then, for each real $B\ge0$, a finite nonnegative $C$. `Controlled` imposes $B$ as a common upper bound on the finite rectangle $0\le k,n\le d$ of seminorm indices. The choice of $C$ precedes $P$, the kernel family and all inputs. |

A finite rectangle covers any finite list of seminorms. Conversely all these seminorms can be compared with the usual derivative and polynomial-weight seminorms in finite dimensions. One may take a common order over $P$ since there are finitely many choices. Allowing a general $C(B)$ matches the stated dependence, and applying the result with $B=1$ after rescaling would give linear dependence for $B>0$. At $B=0$ the zeroth seminorm forces the zero family.

## Conventions and remaining obligations

The paper says “measurable family” without specifying completion. `Admissible.joint` uses joint Borel measurability of evaluation on the plane, positive scales and all vertex variables. This is a natural reading. If completed Lebesgue measurability in the parameters is intended, the predicates differ literally. The usual passage uses a countable dense set of configurations and continuity of each Schwartz function. Replace the parameter functions on this dense set by Borel versions, take a single Borel null set covering all discrepancies, and set the entire family to zero there. Outside that set the original family agrees by continuity with pointwise limits at measurable dense approximants. This gives a jointly Borel version preserving the bounds and cancellations. Fubini discards the parameter null set in the outer integral. This version argument is mathematical and has not been machine checked here.

The parameter measurability and local integrability obligations have separate proofs in `Entangled/Parameters.lean`. The declarations `measurable_local_cost`, `measurable_scale_cost` and `measurable_scale_integrand` cover the input representatives specified by `Inputs` for an admissible family. In particular, the lower integrals here are integrals of measurable functions on the stated domains. The declaration `localForm_integrable` treats every center and every positive scale. The Lean proof compares translates of a radial power envelope and uses Hölder bounds for the inputs after change of variables. It does not need a product kernel or rectangular partition.

**Assessment.** Under the Borel family convention the two target propositions preserve the inequalities, their domains, their quantifier order and required uniformity. They are definitions of propositions. A proof of a restricted estimate, finite stage, or auxiliary implication cannot by itself establish either of them. The repository's verification reports determine the actual proved scope.

## Scope of the two restricted-to-strong results

This paragraph records the statements of two conditional results. The reviewer also contributed the continuous reduction, so this paragraph is not an independent review of its proof.

Both reductions use `lpRestrictedToStrong`. For complex simple inputs bounded by one and vanishing off given measurable sets of finite positive areas $n_e$, the required hypothesis has right side

$$
A n_0 \big(\log(4 n_*/n_0)\big)^C,
\qquad n_0=\min_e n_e,\quad n_*=\max_e n_e,\quad A\ge0,\ C>0 .
$$

This is the loss in (2.1), since $\tau=n_0/(2n_*)$ and $H=\log(2/\tau)$. Both statements quantify over arbitrary measurable simple inputs on such supports. A bound confined to step functions on finite rectangular grids would require an additional approximation argument.

* `dyadic_reduction` takes `RestrictedDyadic` as a hypothesis. The same $A,C$ must work for all selected sets, laws, signs, depths and supports, with areas relative to the unit square. The proof uses real multilinear signed sums of the actual box integrals. It concludes `TheoremOne` for the given graph, branching factor and exponents.
* `ContinuousReduction.theoremTwo_of_restricted` assumes a finite seminorm order and positive loss exponent chosen before the seminorm bound. For each nonnegative seminorm bound it requires one $A$ uniform in the selected set, admissible family, interval $(a,b]$ and simple inputs, with areas on the whole plane. The proof represents the finite-interval cost as an $L^1$ norm via `ContinuousReduction.operator_norm`. The logarithmic window loss serves only to prove continuity. The conclusion is `TheoremTwo`, with the seminorm order enlarged if needed to cover the envelope.

These are implications with the respective uniform restricted estimates as explicit hypotheses. Those estimates remain open in this project.

## Independent AI review of the Comparator specification

The same reviewer compared the four unconditional entry points in `Challenge.lean` with their statements in `Solution.lean`, the underlying definitions and §1 of the paper. The specification separately defines the graph, selected-set condition, exponents, measures, dyadic recursion, kernels and costs. Its six placeholder declarations are isolated in the specification. The other two entry points are the implications reviewed in the preceding section. See also [the review of the final six statements](challenge-review.md). The solution uses separate imports, and the proof terms refer to project theorems. This comparison checks the **scope** of these statements. Comparator execution and the axiom audit are separate checks.

| Entry point | Exact scope relative to the paper |
| --- | --- |
| `dyadic_two_edges` | All generations including the root, arbitrary $q\ge2$, all admissible digits and multipliers, two edges, both exponents two, constant one. The graph hypotheses admit the path and the matching. This is a genuine special case of (1.4) with an explicit constant. |
| `dyadic_depth` | For all graphs and open Hölder exponents, this bounds generations $0$ through $N-1$ with factor $N$. The range is empty for $N=0$. The proof can omit the selected-set condition. The linear loss prevents taking a uniform limit. |
| `continuous_window` | For every graph, transverse tuple and open Hölder exponents, the scale interval is $(a,b]$ with $0<a\le b$. The constant is the product over edges of the inverse absolute determinant to the power $1/p_e$, times the nonnegative part of the seminorm bound $B$ and integral of the fixed envelope, and there is a further factor $\log(b/a)$. No uniform estimate follows as the window grows. |
| `continuous_two_edges` | The fixed graph consists of two disjoint ordered edges. Each sees the same center $(z_1,z_2)$, each input has exponent two and the kernel is the product of two fixed planar Schwartz functions of integral zero. The first conjunct supplies an actual product kernel, so the estimate has nonempty scope. The constant follows the choice of factors and precedes the inputs. |

For the last entry, (1.1) forces a selected vertex on each edge. If neither factor is zero, the paper’s cancellation in these coordinates implies both planar integral-zero conditions by Fubini. A zero factor makes the form vanish. Planar mean zero alone need not imply coordinatewise cancellation. The inequality therefore includes the corresponding nonzero product-kernel case of (1.7) and also cases with weaker cancellation. Its constant is quantified separately for each pair of factors. That quantifier order does not assert uniform dependence on finitely many seminorms across pairs. It does not cover arbitrary center- or scale-dependent kernels, a general transverse configuration, adjacent edges, or a full range of exponents.

The finite-window estimate uses a uniform rectangular array of Schwartz seminorm bounds and may be stated without the joint measurability and cancellation conditions. With no joint measurability assumption its Lean expression uses the nonnegative lower integral. On the paper's admissible families the measurability theorems above give the ordinary Lebesgue integral interpretation. The four unconditional Comparator claims leave both general infinite-scale theorems open.
