# Coverage and remaining estimates

The [statements](../Entangled/Targets.lean) implement both full targets. The [source guide](../blueprints/proof.md) follows the manuscript even where Lean stops. The [all-scale guide](all-scales.md) explains the unconditional cases.

## The two open uniform estimates

Fix the graph and admissible parameters. For inputs dominated by indicators of positive finite areas $n_e$ put $m=\min_e n_e$ and $M=\max_e n_e$. The desired restricted bound in (2.1) is

$$
A m\left(\log\frac{4M}{m}\right)^C,\qquad A\ge 0,\quad C>0.
$$

The uniformity in the truncation and the input partitions is essential. The following two reductions have been proved.

* **Dyadic.** [Grid.Restricted](../Entangled/Grid.lean) involves only finite sums for the first $N$ levels. Take $k\ge N$ and a complex table with $q^k$ entries per coordinate for each edge. A support of $s_e$ cells has area $s_e q^{-2k}$. The theorem `Grid.reduction` derives (1.4) from this premise. [GridMass.lean](../Entangled/GridMass.lean) evaluates the one-coordinate coefficients by interval intersections and gives the exact aligned coefficients. The law for moving between boxes is arbitrary subject to (1.3). The digit vector in the local average is independently uniform.
* **Continuous.** [ContinuousGrid.Tests](../Entangled/ContinuousGrid.lean) requires the same type of bound on the original continuous integral for each positive window $(a,b]$ and a family of kernels satisfying the hypotheses of (1.7). The inputs are tables on $2^k\times 2^k$ equal square cells of $[-j,j)^2$, extended by zero. The order and log exponent are chosen before the seminorm bound, which may enter $A$. The proof interpolates at fixed mesh, takes sample limits on bounded squares, exhausts the plane and then exhausts the positive scale axis. [ContinuousCells.lean](../Entangled/ContinuousCells.lean) expresses the inner integral as a finite contraction against kernel masses. The outside label carries zero input and participates in the zero marginal identities. Center and scale are still continuous.

An alternative pair of proved implications uses arbitrary measurable simple inputs. See [DyadicReduction.lean](../Entangled/DyadicReduction.lean) and [ContinuousReduction.lean](../Entangled/ContinuousReduction.lean). A continuous multilinear map represents each truncation. For the dyadic form one chooses a separate phase at each box. The continuous operator takes values in $L^1$.

## Where the dyadic argument stops

[GridMatrix.lean](../Entangled/GridMatrix.lean) contains `Grid.theoremOne_of_rows_and_matrices`. This is a further reduction of the dyadic grid problem. It suffices to prove two bounds on real arrays over the **actual** finite alphabets and path law. The least-support edge and $\tau=m/(2M)$ stay fixed across the tree.

1. For a selected nonadjacent pair, [Grid.Rows](../Entangled/GridCases.lean) needs the weighted sum of the squared row average at each selected vertex. The exterior weight includes the modulus of the exceptional kernel if neither vertex meets its edge. [AtomPair.lean](../Entangled/AtomPair.lean) proves the exact extraction of both stars, domination by the remaining weight and the two-energy bound. [GridPair.lean](../Entangled/GridPair.lean) sums this over the tree. For a triangle-free graph this is the only premise.
2. For a selected triangle, [Grid.MatrixTests](../Entangled/GridMatrix.lean) needs the weighted sum of the absolute real matrix contractions after freezing all exterior coordinates. This sum includes the absolute exterior factors. It is the same quantity as the contraction over the finite labels, with each edge matrix carrying the square roots of its endpoint masses. [AtomTriangleMatrix.lean](../Entangled/AtomTriangleMatrix.lean) proves the conversion even for zero-mass atoms.

The two bounds are hypotheses. The dichotomy, finite reweighting, complex-to-real expansion, interpolation and limit passages in this reduction are theorems. The expansion pays at most $2^{|E|+|V|}$.

### Exterior distinguished edge

[GridExterior.lean](../Entangled/GridExterior.lean) proceeds further in the case where the distinguished edge misses the triangle. The proof of `Grid.theoremOne_of_vertex_tests` has three remaining premises, with common $A\ge0$ and positive integer $k$.

* The row bound above.
* `Grid.ExteriorStars` requires the six star Hessian costs of the exterior reduction to have weighted sum at most $A m(H+\log(2/\delta))^k$ for every $0<\delta\le1/2$, where $H=\log(4M/m)$.
* `Grid.IncidentMatrices` requires the triangle contraction bound $A m H^k$ only if the distinguished edge meets at least one of the triangle vertices.

For the exterior case, [GridTriangleSum.lean](../Entangled/GridTriangleSum.lean) realizes the path weights and normalizers as a measure and applies the small-mode bound. Set $K=4/\tau^2$ and $\delta_n=(2^{-n}/2)^2/K$. Lean proves $H+\log(2/\delta_n)\le 6(H+n)$ and obtains the factor $32\cdot 6^k\sum_{n\ge0}(n+1)^k2^{-n}$ in front of $A m H^k$. This controls the original grid cost directly, so the proof can use this estimate in place of the stronger intermediate triangle bound. See the [independent AI review](review-graph.md) for the scope of the three premises.

## Supporting results and gaps

| Manuscript | Checked in Lean | Remaining work for general graphs |
| --- | --- | --- |
| §1, (1.1)–(1.7) | Finite simple graphs, complex inputs, orientation, masks, conditional laws, domains and both costs. See the [fidelity notes](fidelity.md). | The arbitrary-graph all-scale conclusions without hypotheses on the missing estimates. |
| §2.1 | One-scale estimates, signed dyadic sums, interpolation, continuous operator norm, both finite grid reductions and limits. | The uniform bounds in the first section above. |
| §§2.2–2.3 and 5 | [GridBounds.lean](../Entangled/GridBounds.lean) proves bounds for the reweighted data, including the Schur test, centering for the original law, a $16H^2m$ bound for motion, and $17H^2m$ for the Hilbert–Schmidt quantity at each level, with $H=\log(4M/m)$. The maximal estimates cover the actual history-dependent laws. | Use the bounds to control the changes of the trace functionals and prove (2.6) and (2.7) on every indicated star. |
| §§3.1–3.2 | Spectral lower bound, Sylvester factorization, exact finite reweighting, nonadjacent star extraction and summation. | Bound the row energies with the exceptional edge inside or outside the star, including its possible weight on two neighbors. |
| §§3.3–3.4 | [LargeSum.lean](../Entangled/LargeSum.lean) and [LargeBound.lean](../Entangled/LargeBound.lean) sum spectral cases for finite real triangle matrices under full-star Hessian and unprojected energy bounds. The small bands and the large complementary projections are constructed. | Instantiate all the incident-edge cases, prove the remaining vertex estimates and supply the outer-measure arguments on the parameter spaces. |
| §4, bounded kernels | [Matrix.lean](../Entangled/Matrix.lean) and [MixedTree.lean](../Entangled/MixedTree.lean) give finite-change bounds, mixed and pure terms, conditional column estimates and frozen-weight tree bounds for one and two groups. | Connect these bounds to the changing matrices for all graph stars and discharge the motion and endpoint hypotheses. |
| §4, distinguished kernel | Chebyshev interpolation at zero, moments, row recovery under sandwich estimates, Schur-controlled resolvent estimates, finite column changes in [MixedRareFinite.lean](../Entangled/MixedRareFinite.lean), coefficient bounds in [MixedRareHessian.lean](../Entangled/MixedRareHessian.lean) and weighted midpoint recovery in [MixedRecover.lean](../Entangled/MixedRecover.lean). | Identify the quadratic coefficients as derivatives where required, prove variation and apply recovery to the concrete weighted stars. |
| §§6.1–6.2 | Cone control and variation under stated hypotheses, Gaussian heat identities, transverse directions, mixed coefficient cancellation and integration of a differential inequality. | Prove maximal budgets and differentiations for the weighted functionals and deduce the uniform shifted estimate of Proposition 3. |
| §6.3 | Symbol cancellation, frequency telescoping, Gaussian mixture domination and [Transfer.lean](../Entangled/Transfer.lean). | Its first hypothesis is a uniform shifted Gaussian bound for $\beta>1$. Its second is the expansion of the integrated local form with the asserted decay and integrability. Both remain hypotheses. |

The nonconstant kernel family in the two-edge proof uses the coordinate cancellation of the paper. The separate fixed-product proof needs only planar mean zero. [PairCancellation.lean](../Entangled/PairCancellation.lean) gives the implication under admissibility for nonzero factors, and constructs admissible product families.

The manuscript's applications to named singular integrals, its equivalent multiplier statements, and its sharpness results are outside these claims. In particular there is no unconditional Lean proof of the triangular Hilbert transform estimate here.
