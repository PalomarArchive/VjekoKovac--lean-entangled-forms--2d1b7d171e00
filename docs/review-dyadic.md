# Dyadic proof review

> This report covers the first commit, `68a7028`. For the expanded results, see the [new statement review](review-challenge-v2.md), [dyadic review](review-dyadic-v2.md), [continuous review](review-continuous-v2.md) and [finite grid review](review-grids.md).

This is an AI review by a separate Codex agent. I compared the dyadic
claims with §§1.1, 2.1, 3.2 and 5 of Vjekoslav Kovač's manuscript dated
16 December 2026. I wrote `Uniform.lean` and excluded that file from my
independent review. The dependency on its integral splitting identity is
identified below. I also worked on the continuous side and make no
independent review claim for it here.

**Finding.** I found no material discrepancy in the two unconditional dyadic
claims in `Challenge.lean` and `Solution.lean`. The two-edge estimate has
constant one and sums all generations at exponents `(2,2)`. The estimate
for an arbitrary graph at general interior exponents grows linearly with
the number of generations. The general reduction retains a substantive
hypothesis.

## Statement and measure checks

I compared the definitions in `Common`, `Interval`, `Boxes` and `Targets`
with the two dyadic specifications. The graph has distinct endpoints,
injective unordered pairs and no isolated vertices. The choice of endpoint
order is free. The local measure is a product of normalized Lebesgue
restrictions to half-open intervals. At each box the path law gives every
pair of prescribed edge digits mass $q^{-2}$, even if other digits are
correlated. The next digit vector is prepended to the path. Depth zero
therefore evaluates the root before any transition. The multiplier
conditions allow complex values, require a zero sum over the digits at
each selected vertex, and fix every other multiplier to one on the cell.

The functions are given on the plane with the norm measured on the unit
square. The proofs in `Marginal.lean` and `BoxLp.lean` provide the null-set and integrability
checks even for zero-weight paths. In particular `cost_eq` proves that
the guarded local cost equals the norm of the Bochner integral on the
inputs in question. No non-integrable local form contributes a spurious
zero to the theorem.

## Two edges

I read the proofs in `Adjacent.lean`, `Matching.lean`, `Orientation.lean`
and `TwoEdges.lean` together with the main calculations in `Row`,
`RowSum`, `Variance`, `Centered`, `Energy` and `Independence`.

- In the matching case, the integral of the unmodulated product
  factorizes inside each child. The proof uses `integral_mask_split`
  from the uniform splitting module. The centering
  calculation sums a digit at a selected vertex outside a given edge.
  This kills the constant and both single-edge terms in the expansion
  of the centered product. Only after Cauchy–Schwarz do the two
  individual variances change from uniform digit averages to averages
  for the path law. Each variance depends on just one edge pair.
- In the adjacent case, simplicity forces distinct leaves and the
  selection condition forces both leaves to be selected. The sign of
  the common vertex is allowed to be nontrivial. The product integral
  splits at fixed common coordinate, where the leaf terms are square
  integrable for almost every slice. The local estimate uses the
  one-leaf digit variance and the potential given by the squared
  unmodulated leaf average integrated in the common coordinate.
  `row_pair_average` uses only the law of that coordinate and one leaf.
  The two leaves may be correlated under the path law.
- In each case the expected increments telescope up to the leaves of
  depth $N$. The boundary estimate is the original squared edge norm.
  Weighted Cauchy–Schwarz and the supremum of nonnegative partial sums
  then give the claimed constant. The proof uses scalar quadratic
  potentials in this special case, bypassing the general matrix argument.
- The orientation change swaps the input arguments on precisely the
  edges whose right endpoint is the chosen common vertex. It preserves
  the graph product pointwise and the norms by symmetry of product
  measure. The swapped two-digit event has the same required mass.
  `two_edge_bound` splits into disjoint and intersecting pairs with no
  residual incidence or ordering hypothesis.

## Arbitrary graphs

In `Dyadic.lean`, projection onto each edge followed by joint Hölder
bounds every generation by the product of norms. The resulting
`dyadic_depth` estimate uses generations $0,\ldots,N-1$, with the
empty sum for $N=0$. It does not need the selection condition.
The theorem `dyadic_iff` requires one constant for every truncation,
so taking a supremum of the bound with factor $N$ cannot prove (1.4).

I followed the separate reduction through `BoxMap.lean`, `Phase.lean`,
`DyadicReduction.lean` and `Extension.lean`. I checked the statements
and the conversion of the logarithmic factor in `Interpolation.lean`.
The complex phase is chosen for the fixed inputs and then held fixed
when applying real multilinearity. The depth-dependent bound proves
continuity of this finite map. The interpolation constant is chosen
before the maps, which removes this depth dependence **if** the
restricted estimate holds. The latter requires, for arbitrary complex
measurable simple functions bounded by indicators of positive finite
areas, a bound uniform in depth, signs and transition laws of the form

$$
A n_0 \bigl(\log(4 n_*/n_0)\bigr)^C,
\qquad A\geq 0,\quad C>0.
$$

This matches (2.1) at zero shift variance since $2/\tau=4n_*/n_0$.
The input class of the reduction includes simple functions on general
measurable sets. A future proof starting with rectangular grids must
also justify passage to this class, or modify that reduction.
I did not check every internal combinatorial lemma of the interpolation
module, establish the restricted estimate, or verify the general
Bellman, matrix or maximal-function arguments.

## Independent readback

I queried the local compiled modules using Lean 4.35.0, with
`import Entangled.TwoEdges` and `import Entangled.DyadicReduction`.
I used `#check` for `Entangled.two_edge_bound` and
`Entangled.dyadic_reduction`. The latter prints
`(h : Entangled.RestrictedDyadic G q A C) : Entangled.TheoremOne G q p`
after its other parameters. Each of the following five `#print axioms`
queries reported the same three dependencies, `propext`, `Classical.choice`
and `Quot.sound`.

```lean
#print axioms Entangled.two_edge_bound
#print axioms Entangled.dyadic_truncation
#print axioms Entangled.dyadic_reduction
#print axioms Entangled.adjacent_bound
#print axioms Entangled.matching_bound
```

This readback used the workspace build. It was not a second clean
build or an independent kernel implementation. The separate project
verification reports cover the checking commands run on the submission.
