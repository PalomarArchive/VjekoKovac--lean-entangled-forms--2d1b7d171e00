# AI review of the dyadic extensions

A separate Codex agent reviewed the new dyadic proofs against §§1.1, 2.1–2.2, 3.2, 4.3
and 5 of Vjekoslav Kovač’s manuscript of 16 December 2026. This supplements the
[earlier review](review-dyadic.md) of the two-edge Hilbert space estimate, the
finite-depth bound and the conditional reduction. I wrote `Uniform.lean`, so my review
treats its `box_split` and `integral_mask_split` lemmas as dependencies. I did not
review my own code independently.

## What the statements cover

The three new unconditional dyadic estimates in `Challenge.lean` retain the entire
conclusion of (1.4) under the indicated graph restrictions. I checked the matching
declarations in `Solution.lean` and their proofs in the library.

| Declaration | Extra hypothesis |
| --- | --- |
| `dyadic_two_exponents` | Exactly two edges |
| `dyadic_all_matchings` | Every two distinct edges have disjoint endpoints |
| `dyadic_all_stars` | Some fixed vertex lies on every edge |

Each conclusion unfolds to `TheoremOne G q p`. Its constant is a nonnegative real
chosen for the fixed graph, integer $q\ge 2$ and real exponents $1<p_e<\infty$ with
$\sum_e1/p_e=1$. The order of quantifiers makes it uniform over the selected set,
transition laws, multipliers and complex inputs. In particular the laws can change at
each box and need only give probability $q^{-2}$ to each prescribed digit pair on each
edge. The local integral uses the independent cell measures. Its absolute value is
taken before summing over boxes, including the root. The norms use normalized Lebesgue
measure on $[0,1)^2$. Equality almost everywhere on this square is sufficient by
`local_congr`.

The path with three edges in §1.3 and the triangle in §1.4 both fall outside the three
rows. The auxiliary estimates below leave steps of the general argument open.

## Restricted estimates and proof structure

I read the scalar, path and matching modules and traced their final calls to
`dyadic_reduction`. I also checked the interpolation argument in `Interpolation.lean`
and `Extension.lean`, including the discrete summations that the earlier review left
out.

1. For complex simple inputs bounded in modulus by indicators, write $n_e$ for the
   positive area of the bounding set, $n_0=\min_e n_e$ and $n_*=\max_e n_e$. The
   scalar proofs take $c=n_0/n_*$, twice the paper’s $\tau$. Thus
   $\log(4/c)=\log(2/\tau)=H$. The densities used in the proof are averages of **input
   moduli**. Their integrals are bounded by the support areas even if the functions
   take values strictly between zero and one. The opening comment of `Scalar.lean` was
   clarified during review.
2. With $x=u+c$, the potential in `Scalar.lean` is

   $$
   20(K+1)x\log(x/c)+2|a|^2/x+2x|b|^2 .
   $$

   Here $u$ dominates $|a|$ and $K$ bounds its one-step growth. This $K$ is separate
   from the Schur bound in §2.2. The entropy increment pays for the two error terms
   with coefficients 6 and 4. After averaging, the linear terms vanish by the mean and
   variance identities. The remaining terms control the two variances with reciprocal
   weights. The root potential is nonnegative. The terminal estimate and $c n_*=n_0$
   give $(40(K+1)+6)n_0H$ in the two-edge proofs and in the matching proof.
3. For two disjoint edges, `ScalarMatching.lean` uses centering and Cauchy–Schwarz.
   Within each child the unmodulated integrals factor. Only the individual variances
   are transferred to the path law. For two adjacent edges, `PathDigits.lean` and
   `Path.lean` integrate over the common coordinate after conditioning on its digit.
   Both leaves must be selected. The conditional law for a common digit $l$ is
   $q w_t(d)\mathbf 1_{d_i=l}$. The pair rule makes each leaf digit uniform. No joint
   independence of the leaves is assumed. The common multiplier has modulus at most
   one. Recombining the child integrals recovers the original path weights. The growth
   bounds are $K=q^{|V|}$ for the matching and $K=q$ for a conditioned leaf. These
   bounds hold even at zero-weight children.
4. For arbitrary matchings, `PathMatching.lean` factors the modulated integral over
   disjoint coordinate sets. Every vertex belongs to exactly one edge, so every
   multiplier is counted once. In `ScalarLeaf.lean` an edge with a selected endpoint
   supplies a variance bound. The condition $P\nsubseteq e$ and the absence of
   isolated vertices give such an edge distinct from each specified edge. In
   `ScalarProduct.lean` and `ScalarMany.lean` the smallest-support edge can be
   inactive. In that case two other, distinct active edges supply the variances,
   weighted by the density on the distinguished edge. In `ScalarWide.lean` their
   common weight is a running maximum $W\ge c$. Its growth is paid for by
   $\Delta W\le u_{\mathrm{child}}\Delta\log W$. Only the initial sign of this second
   potential is needed for telescoping.
5. For arbitrary stars, `StarFactor.lean` projects the box measure to the product of
   the center measure and all leaf measures. Simplicity gives distinct leaves. The
   selection rule supplies a selected leaf outside any given edge. In
   `StarDisintegrate.lean` the point of the center interval fixes its digit almost
   everywhere on each child interval. A mismatched digit has conditional coefficient
   zero. Induction gives both integrability and the exact recovery of each original
   generation after integrating the conditional tree over the center. In
   `ScalarProductWeight.lean` and `Star.lean` the distinguished edge and $c$ are
   chosen globally, so a section of zero area causes no division by zero. The terminal
   term $2c\sum_e n_e$ is bounded by $2|E|n_0$. The resulting restricted estimate is
   $(40(q+1)+4+2|E|)n_0H$.
6. The two incidence alternatives in `TwoAll.lean` exhaust all simple graphs with two
   edges. In `Orientation.lean`, swapping arguments on just the reversed edges
   preserves the product pointwise, preserves the norms by symmetry of square measure
   and transports the digit law and the selection condition.
7. For the passage to general inputs, `Phase.lean` linearizes a fixed finite sum by
   choosing a complex phase at each box. The phases are then held fixed. The resulting
   real multilinear map in `BoxMap.lean` and `DyadicReduction.lean` is continuous by
   the depth-dependent bound. Its restricted estimate is uniform in depth. In §2.1 the
   paper starts on rectangular grids. Here the restricted estimates already apply to
   measurable simple functions on arbitrary measurable supports. The expansion omits
   null levels, normalizes amplitude level $l$ by $2^{l+1}$ and groups levels by
   dyadic area. The bound within each group has factor 4 before the power $p_e$.
   Taking $\epsilon=\tfrac12\min_e(1/p_e)$ leaves equal slack for the logarithm.
   Fixing the differences of area indices gives injective projections onto each single
   index, so finite Hölder applies. The remaining geometric sums have ratio
   $2^{-\epsilon/|E|}<1$. The interpolation constant is chosen independently of the
   continuous multilinear map. Density extends the bound from simple inputs, and the
   supremum of nonnegative partial sums removes the depth cutoff.

The scalar proofs use the support comparison, conditional means, cancellation and
telescoping of the manuscript. They use special scalar potentials in place of its
general matrix estimates. I found no missing hypothesis in the graph cases checked.

## Checks on the general dyadic weights

I read `Maximal.lean`, `MaximalBudget.lean`, `MaximalMotion.lean`,
`MaximalSchur.lean`, `MaximalSize.lean`, `MaximalWeak.lean` and `MaximalSegment.lean`,
and the tree calculation in `Summation.lean`.

- The distinguished kernel has modulus $u$ between zero and one. The two endpoint
  numerators are running maxima of row and column averages over all ancestors
  including the current box, floored at $\tau/2$. Their running normalizer is floored
  at $\tau$. The proof uses the pair law on the distinguished edge in both orders. The
  excess in the budget uses the two separate cutoffs from §5.
- The budget estimate uses a logarithmic potential. Its first part controls the row
  excesses. The normalizer can rise only where it is bounded by twice the sum of those
  excesses. This gives a decreasing conditional expectation for the combined
  potential. For $0<\tau\le1/2$ the expected budget at any depth is at most
  $16H^2\int u$, including the leaf generation. Separately, the weak inequalities
  concern the running maxima along these finite chains. The first is integrated over
  the remaining row variable. For the second, the cutoff is raised to the test
  threshold before stopping.
- The changed kernel satisfies $m\gamma_a\gamma_b S=U$ pointwise and $|S|\le4/\tau^2$.
  The new densities have mass at most one. For a measurable bounded input, the
  weighted row and column integrands reduce to $u$ divided by a positive fixed
  numerator and are integrable. The companion lemma `schur_integrable` makes this
  explicit, avoiding any reliance on the default value of a Bochner integral outside
  its domain.
- The estimate `hs_restricted` gives $17H^2n_0$ at any generation, where $n_0$ is the
  area bound of the distinguished input and $\tau=n_0/(2n_*)$. The kernel being tested
  may depend on the path and must be bounded by a fixed support indicator. The proof
  uses $\tau n_*=n_0/2$ and the original projected support measure.
- Along the linear segment from the frozen parent to the child, the two average
  inequalities in §2.2 persist up to a factor $q$. The weighted integral of the
  absolute change of each density is bounded by $q$ times the motion.
- The changes in endpoint weights are integrated on the **child** intervals. Their
  expected sum together with the normalizer change equals the expected increment of
  the budget. The expected sum of the motion is at most $16H^2\int u$ at every depth.
  The theorem `Maximal.dyadic_telescope` still takes a bound on the change of a given
  functional from frozen to actual weights as a hypothesis and leaves its terminal
  value explicit. This review does not certify the full system of matrix or vertex
  estimates needed to close that argument for arbitrary graphs.

## The separate finite-grid reduction

I read `Grid.lean`, `GridCellsBase.lean`, `GridCells.lean`, `GridLocal.lean`,
`GridRestriction.lean` and `GridLimit.lean`. The paper sums through generation $n$ and
refines through $n+1$. Here the sum uses `range N`, hence generations $0,\ldots,N-1$
with $N=n+1$. The hypothesis `Grid.Restricted` tests complex tables on meshes of side
$q^k$ for every $k\ge N$. Each support area is its cell count times $q^{-2k}$. The
clamp on the floor function used to label coordinates has no effect on $[0,1)$,
including its half-open subdivision boundaries.

The finite formula first averages over all $q^{|V|}$ child vectors uniformly. For each
child, the coefficient of a vector of labels is the product of its one-dimensional
cell probabilities on the **child** intervals. The multiplier is evaluated on that
child’s digits. The law for moving between boxes reappears in `level`. This agrees
with (1.3)–(1.4) even for a child of transition weight zero. The measures of grid
fibers at the root and the factorization on each box are both proved in Lean.

I checked the further identities in `GridMass.lean` and `GridAtoms.lean`. At a
box of depth $l\le k$, the labels of each coordinate with nonzero mass form a
consecutive block of length $q^{k-l}$, with equal masses. Their pair marginals
along each edge are preserved in expectation at every refinement. The finite
product law in `form_eq_total` uses atoms consisting of a digit and a finer grid
label. The two components of a single atom may be dependent. Its digit marginal is
uniform, giving the required cancellation even in the presence of zero-mass atoms.

The signed map transports to the finite space by a measure-preserving projection. The
interpolation constant is chosen before this space and before the map. Only Schwartz
representatives are sampled at the lower-left corners. Pointwise convergence and a
constant integrable majorant on the square give convergence in each finite $L^{p_e}$.
Schwartz density then handles arbitrary representatives. Thus the proof avoids
assigning meaning to point samples of an arbitrary $L^p$ class. I compared the
definitions of `Grid.tag`, `Grid.mass`, `Grid.form` and `Grid.Restricted` in
`Challenge.lean` with these proofs. The entry `dyadic_from_grids` in
`Solution.lean` applies `Grid.reduction` with the same hypothesis of a uniform
restricted estimate on tables.

## Independent Lean checks

I compiled [DyadicCases.lean](examples/DyadicCases.lean) with Lean 4.35.0 using the
workspace build. It specializes the matching and star results to three edges, $q=2$
and exponents $(2,3,6)$. All edges share one pair of independent fair bits, so
inconsistent digit assignments have weight zero. Each edge still has the prescribed
pair marginal. In each graph the first edge has no selected endpoints. The star has
the center second on every edge.

For the star the example also evaluates the root on a two-by-two grid. Matching the
two selected inputs to the leaf signs gives one. Constant inputs give zero. Using the
transition law inside the root for those constant inputs instead gives one. This last
check detects a confusion between the two measures that would change the left side in
(1.4).

To replay from the repository root after the library build, run

```sh
lake env lean docs/examples/DyadicCases.lean
```

The example produced the following output.

```text
'CheckCases.matched_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CheckCases.star_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'CheckCases.root_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'CheckCases.root_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'CheckCases.wrong_average' depends on axioms: [propext, Classical.choice, Quot.sound]
```

I also ran separate `#check` and `#print axioms` queries on the compiled modules. The
31 axiom queries included `dyadic_two_all`, `dyadic_matching_all`, `star_theorem`,
`scalar_step`, `wide_tree`, `Star.disintegrate`, `lpRestrictedToStrong`,
`dyadic_reduction`, `Grid.reduction`, `Grid.local_eq`,
`Grid.form_eq_total`, `Grid.mass_aligned`, `Maximal.budget_support`,
`Maximal.schur_integrable`, `Maximal.density_variation_sum` and
`Maximal.hs_restricted`. Every query reported only `propext`, `Classical.choice` and
`Quot.sound`. The examples and these checks are independent of the project’s
Comparator run. I did not perform a separate clean build, audit Mathlib or run a
second kernel. This review includes no human certification.
