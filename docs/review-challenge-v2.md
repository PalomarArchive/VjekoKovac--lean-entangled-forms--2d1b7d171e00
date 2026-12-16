# Independent AI review of the expanded Comparator challenge

A separate Codex AI agent compared the new statements of `Challenge.lean` with §1 of Vjekoslav Kovač’s manuscript of 16 December 2026. This is a review of the mathematical specification, performed independently of the proofs of the four new special cases. The reviewer previously contributed the continuous restricted-to-strong reduction and the matrix estimates for a triangle. This report does not count as an independent proof review of those contributions.

The reviewed ten-entry specification had SHA-256 digest `1266000b3ca02757db79da80b9226643d631ed3e27111ddd7effa7be3bbe876d`. The earlier review in [fidelity.md](fidelity.md) covers the common definitions, initial estimates and two conditional reductions. This review covers the four additional entries.

## Dyadic cases

All three dyadic entries conclude the same proposition `TheoremOne G q p`. The hypotheses $q\ge2$ and $1<p_e<\infty$ with $\sum_e1/p_e=1$ are inside this proposition. The finite nonnegative constant is chosen after $G,q,p$ and before the selected set, laws, signs and inputs. It is independent of the generation. The weights may depend on the entire box, with uniform independent digits required only on each edge. The box average uses the independent product measure. The series starts at zero and takes the modulus separately at every box. These conventions match (1.1)–(1.4).

| Declaration | Extra restriction | Scope after unfolding the graph hypotheses |
| --- | --- | --- |
| `dyadic_two_exponents` | Exactly two edges | The graph is a two-edge path or a pair of disjoint edges. Simplicity rules out a repeated edge and incidence excludes additional isolated vertices. The input exponents are arbitrary finite conjugates strictly greater than one. |
| `dyadic_all_matchings` | Distinct edge endpoint sets are disjoint | Any finite matching with at least two edges and no isolated vertices. Vertices may be labeled and edge ends ordered arbitrarily. The selected set must meet at least two different edges. Pairwise digit constraints allow dependencies between those edges. |
| `dyadic_all_stars` | A single specified vertex belongs to every edge | An arbitrary finite star with at least two leaves. Simplicity makes the leaves distinct, and incidence excludes other vertices. Selection requires at least two distinct selected leaves. The center may also be selected. Either endpoint order is allowed independently on every edge. |

For a star, if there were at most one selected leaf, the edge through that leaf, or any edge when no leaf is selected, would contain the whole selected set. Conversely, two selected leaves cannot lie on a common edge. This checks the precise cancellation restriction without imposing cancellation at the center. The star entry concerns the entire graph. A local star inside a graph with additional edges requires further estimates.

The two-edge conclusion is contained in the union of the matching and star graph classes. These claims are genuine all-generation cases of Theorem 1. They do not address a three-edge path, a triangle, or all graphs by combining components.

## Continuous case

The entry `continuous_two_general` adds exactly the hypothesis that the edge index type has cardinality two and concludes `TheoremTwo G L (fun _ => 2)`. The reciprocal sum is then $1/2+1/2=1$, so the Hölder premise is attainable and automatic for this graph size. Both a two-edge path and a pair of disjoint edges are included. Each pair of endpoint forms must have nonzero determinant. Nonadjacent forms may coincide.

The proposition continues to quantify over every selected set satisfying (1.1), all complex inputs of finite $L^2(\mathbb R^2)$ norm and all admissible, uniformly Schwartz kernel families. It requires coordinatewise cancellation at each selected vertex with the other variables fixed, as in (1.6). No product, translation invariance or fixed scale profile appears in this statement. The seminorm order is chosen before the family, and a common bound for those seminorms may enter the constant. The order of integration, local absolute value, factor $T^{-|V|}$ and full range of $dT/T$ in (1.7) are retained. The convention for joint Borel measurability is detailed in the earlier review.

This is the two-edge, equal-exponent case of Theorem 2 with unrestricted admissible kernels. It does not cover other conjugate pairs or three or more edges. In particular it leaves the nonfactorized triangular example open.

## Assessment

The four additional statements preserve their claimed special cases. Their combined scope is strictly narrower than the pair of general theorems. Neither the finite-window and finite-depth estimates nor the conditional reductions close this gap. Proof checking, the final declaration list and permitted-axiom checks are recorded separately by the build and Comparator reports.
