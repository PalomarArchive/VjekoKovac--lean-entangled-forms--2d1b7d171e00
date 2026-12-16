# What remains to prove

The two targets are propositions in [Targets.lean](../Entangled/Targets.lean).
The [source guide](../blueprints/proof.md) follows the manuscript even where Lean stops.
In the table, a named implication gives only its conclusion **under its displayed hypotheses**.
The table distinguishes the full target from supplementary calculations.

## The two principal open estimates

Fix the graph and the exponents. For measurable sets of positive finite areas $n_e$ put
$m=\min_e n_e$, $M=\max_e n_e$. The missing bound for simple inputs
$|F_e|\leq \mathbf 1_{S_e}$ is

$$
A m\left(\log\frac{4M}{m}\right)^C,\qquad A\geq 0,\quad C>0.
$$

* For (1.4) the precise premise is [RestrictedDyadic](../Entangled/DyadicReduction.lean).
  Its left side is a real sum through level $N-1$. The hypothesis applies to all
  $N$, laws, signs, selections and supports with the same constants.
  The proof of the implication linearizes the absolute values, establishes
  multilinearity and continuity on the quotient spaces, uses interpolation and removes the depth limit.
* For (1.7) see [ContinuousReduction.Restricted](../Entangled/ContinuousReduction.lean)
  and the quantifiers in `theoremTwo_of_restricted`. This is a hypothesis directly
  on the general kernels. It requires uniformity on every $(a,b]$ with $0<a\le b$.
  The seminorm order and log exponent are fixed before the seminorm bound.
  The Lean proof identifies the cost with the norm of a continuous multilinear
  map into $L^1$, uses the simple-function estimates and exhausts $(0,\infty)$.

In both implications the hypothesis concerns arbitrary measurable simple inputs.
One still needs to pass from rectangular grids to that class if the estimates
are first proved only on grids. The continuous alternative in §6.3 below
works directly with a shifted Gaussian estimate and an expansion hypothesis.

## Correspondence with the source

| Part | Checked in Lean | Remaining work for general graphs |
| --- | --- | --- |
| §1, (1.1)–(1.7) | Finite simple graphs, both costs and input classes, uniformity of constants, edgewise laws, arbitrary selected sets, determinant and seminorm conditions. The propositions compile. | Prove them without the restricted hypotheses. |
| §2.1, one scale | `marginal`, `joint_holder`, `dyadic_level`, `local_change`, `affine_edge_map`, `continuous_scale`, `localForm_integrable` and parameter measurability. | The one-scale bounds alone grow with the number of scales. |
| §2.1, interpolation | `restrictedInterpolationUniform`, `finiteRestrictedToStrong`, `lpRestrictedToStrong`, signed sums, continuous operator norm and both limit passages. | Uniform indicator estimates above. |
| §2.2–2.3 | The independent product measures and original edge integrals are concrete. The matrix module treats finite real Gram operators. | Construct the two changing vertex measures with the required Schur bounds and budgets. Establish (2.6) and (2.7) for every relevant star, partition and parameter. |
| §3.1–3.2 | `selection_cases`, the spectral lower bound and Sylvester factorization, `Spectral.off_diagonal_split`, and the two-edge quadratic proof. | Combine weighted star bounds on the joint spaces, including the distinguished edge and arbitrary outside vertices. |
| §3.3–3.4 | `Triangle.weighted_contraction` handles a finite contraction with the stated spectral and factorization data. `Triangle.short_sum` sums under its integrated hypotheses. | Produce those data, prove the remaining large-mode and external-edge estimates, including intersection in just one vertex, and sum with the correct weights. |
| §4, bounded kernels | `Spectral.gram_product_hessian`, `pure_product`, `hessian_order`, `finite_change`, `row_expectation` and related inequalities. | Mixed column terms, full estimates for products on the original cell spaces and changing weights. |
| §4, distinguished kernel | Chebyshev interpolation at zero, moment identities, a noncommutative resolvent expansion and a row recovery bound (`Resolvent.recover_row`). | Verify all hypotheses for the concrete kernels, especially the resolvent column inequality and motion of both measures. |
| §5 | Exact marginal projection, tilted law and Jensen, conditional telescoping in `dyadic_test`, all generations for any two-edge graph at $(2,2)$. | Supply the pointwise motion, endpoint, column and Taylor bounds and weak-type maximal estimates for the actual stars. |
| §6.1–6.2 | Cone control and variation under specified hypotheses, elementary Gaussian heat identities, transverse directions, mixed coefficient cancellation, and integration of a differential inequality. | Prove the budgets and differentiations for the full weighted operator functionals and deduce the shifted estimate of Proposition 3. |
| §6.3 | Symbol cancellation and frequency telescoping, Gaussian mixture domination and `Transfer.continuous_of_gaussian_and_expansion`. | Its first hypothesis is a uniform shifted Gaussian bound for $\beta>1$. Its second is the expansion of the integrated local form with the asserted uniform decay and integrability. Both remain hypotheses. |
| Two fixed planar factors | A separate Plancherel proof for a matching with common centers, including an actual product Schwartz kernel, extension to arbitrary $L^2$ inputs, and the coordinate-cancellation comparison. | General center maps, variable kernels, the remaining graphs and exponents, and uniform seminorm dependence in the full theorem. |

## Independent checks on the two-edge arguments

In addition to the separate AI reports, the integrating Codex agent inspected the
uniform split and product-kernel steps. In `Entangled.box_split` in [Uniform.lean](../Entangled/Uniform.lean), testing a rectangle gives a product of the one-coordinate
sums, hence $q^{|V|}$ times the parent rectangle probability before normalization.
The coefficient divides by this same cardinality. The independent split uses no
path probability. In `mask_child` the pointwise constant holds almost everywhere
in the child, which is exactly what `integral_congr_ae` requires.
The continuous change-of-variables lemma checks integrability in both directions
as well as the value, so the guard cannot be bypassed by a zero default integral.
The planar estimate assumes both factors have integral zero. With coordinate
cancellation a nonzero product has that property by `pair_admissible_mean`.
The degenerate product is zero. `exists_admissible_pair` constructs an admissible
product when each factor cancels in its first coordinate.

The examples, multiplier corollaries and sharpness counterexamples in the manuscript
are outside this formalization. In particular there is no claimed Lean bound for
the triangular Hilbert transform here.
