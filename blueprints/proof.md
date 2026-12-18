# Proof guide for Theorem 2

The public theorem `Entangled.continuous_from_gaussian` is a checked implication. Its only additional mathematical hypothesis is `ContinuousGrid.GaussianBound G L` under transversality and the open Hölder conditions. The statement includes the full conclusion (1.7). The missing Gaussian estimate is a substantial part of the proof.

## 1. The precise estimate still required

Write $g_s(x)=(2\pi s)^{-1/2}\exp(-x^2/(2s))$, $h_s=\sqrt{s}\,g'_s$, and

$$
H_t^P(v)=\prod_{i\in P}h_{t^2}(v_i)\prod_{i\notin P}g_{2t^2}(v_i).
$$

For integers $n\ge1$ and $j\ge0$, split each axis of $[-n,n)^2$ into $2^j$ equal half-open intervals. Use arbitrary real tables $U_e$ bounded in absolute value by one, vanishing off prescribed nonempty cell sets $S_e$. Let $F_e$ be the corresponding step functions, extended by zero. Define

$$
s_e=|S_e|(2n/2^j)^2,\quad s_0=\min_e s_e,\quad s_*=\max_e s_e,
\quad \tau=s_0/(2s_*),\quad H=\log(2/\tau).
$$

Prove that some $c,M\ge0$ and $k>0$ work simultaneously for all selected sets, tables, prescribed supports, $\beta>1$ and $0<a\le b$ in

$$
2^{-N/2}\int_{(a,b]}\int_{\mathbb R^V}\int_{\mathbb R^2}
\left|\int_{\mathbb R^V}\mathcal F(x) H_t^P(x-Lz-y)\,dx\right|
dz\,\prod_i g_{\beta t^2}(y_i)\,dy\,\frac{dt}{t}
\le M(1+\beta)^c s_0 H^k.
$$

This is exactly the finite-table hypothesis in [RealWindows.lean](../Entangled/RealWindows.lean), written here before replacing the inner integral by the finite sum. Lean stores the tables as complex entries with zero imaginary part. Support sets may strictly contain the nonzero cells.

The factor $2^{-N/2}$ divides **all** vertex multipliers by $\sqrt2$, including the inactive ones. The exterior cell has index zero and contributes to the probability and cancellation identities. Its padded edge inputs vanish. `shiftMass_mul_mask`, `shiftMask_cancel`, `shiftTable_eq` and `unitShiftTable_scales` in [ShiftCells.lean](../Entangled/ShiftCells.lean) prove the exact conversion. `complex_shift_of_real` in [RealShift.lean](../Entangled/RealShift.lean) costs at most $2^{|E|}$ and preserves the prescribed sets.

## 2. Why this suffices for arbitrary Schwartz families

The series construction below is unconditional. It is independent of the graph estimate.

1. For a fixed admissible kernel, cancellation in coordinate $i$ gives $\widehat\varphi(\xi)=0$ when $\xi_i=0$. [ShiftForward.lean](../Entangled/ShiftForward.lean) proves this with the negative Fourier phase, transporting product coordinates to Euclidean space by a volume-preserving map.
2. The paper integrates in physical space. Here we divide on the Fourier side. If $f(x)=0$ when $x_i=0$, let $A_i(u)x$ replace $x_i$ by $ux_i$ and put $g(x)=\int_0^1\partial_i f(A_i(u)x)\,du$. Then $x_i g(x)=f(x)$. Near the hyperplane the segment estimate controls all derivatives. For $|x_i|\ge1$, rescale the coordinate and use a fixed smooth extension of the reciprocal near one. [Division.lean](../Entangled/Division.lean) proves a finite-seminorm estimate for the quotient. [MixedDivision.lean](../Entangled/MixedDivision.lean) iterates this argument, retaining the remaining zeros. Thus $\widehat\varphi(\xi)=(\prod_{i\in P}2\pi\mathrm i\xi_i)\psi(\xi)$ for a Schwartz function $\psi$.
3. [ShiftSymbol.lean](../Entangled/ShiftSymbol.lean) computes $q=\widehat H_1^P$ and proves $\widehat H_t^P(\xi)=q(t\xi)$. Take a smooth compactly supported cutoff $\chi$ equal to one near zero, $\chi_0=\chi$ and $\chi_j(v)=\chi(v)-\chi(2v)$ for $j>0$. The coefficient $b_j(v)=\chi_j(v)\widehat\varphi(2^jv)/q(v)$ is defined by the cancelled formula even at zeros of $q$. [SymbolPiece.lean](../Entangled/SymbolPiece.lean) gives $2^{-j}$ decay in any fixed finite rectangle of Schwartz seminorms. [SymbolBounds.lean](../Entangled/SymbolBounds.lean) makes both the order and the constant uniform in $P$ by finiteness.
4. For $t_j=2^{-j}T$ the partial sums of $q(t_j\xi)b_j(t_j\xi)$ eventually agree with $\widehat\varphi(T\xi)$ at each frequency. [ShiftDecay.lean](../Entangled/ShiftDecay.lean) controls the rescaled inverse transforms by a summable envelope. [FrequencyLimit.lean](../Entangled/FrequencyLimit.lean) proves the spatial identity using Fourier uniqueness and absolute summability of the convolution norms in $L^1$.

$$
T^{-N}\varphi(\cdot/T)
=\sum_{j\ge0} H_{t_j}^P *
       \left(t_j^{-N}\check b_j(\cdot/t_j)\right).
$$

5. [SpatialSeries.lean](../Entangled/SpatialSeries.lean) justifies insertion against bounded graph inputs, translation by $Lz$, Fubini and the integrated series. The coefficients can be chosen for each fixed $z,T$. Only their common majorant is used in the outer integrals. Theorems `Transfer.spatialSeries_controlled` and `Transfer.expansion_bounded` in [GeneralKernels.lean](../Entangled/GeneralKernels.lean) quantify the finite-seminorm dependence before choosing the family.
6. Fix one positive integer $A>c$. The majorant is dominated by a mixture of shifted Gaussians with density factor $\beta^{-A}d\beta/\beta$ on $(1,\infty)$. [Transfer.lean](../Entangled/Transfer.lean) sums the positive terms by Tonelli and scale invariance. The geometric sum is 2 and the variance factor is at most $2^c/(A-c)$. Consequently the restricted cost still has the form $C_B s_0 H^k$. This argument needs no claim about the point mass at $\beta=0$.
7. [GridTransfer.lean](../Entangled/GridTransfer.lean) applies this argument to the tables before invoking [ContinuousGrid.lean](../Entangled/ContinuousGrid.lean). Interpolate on the finite measured space of cells, take sample limits on bounded squares, exhaust the plane and then exhaust the positive scale axis. This gives every complex input in the full Hölder range. No arbitrary-input expansion is needed.

## 3. Checked preparation for the remaining Gaussian estimate

These results belong to the supporting library. They are available for the missing argument even when the proof of the conditional implication does not use them.

| Part of the manuscript | Checked result |
| --- | --- |
| §§2.1–2.2 | [ShiftProjection](../Entangled/ShiftProjection.lean) proves the edge projection with Jacobian $\lvert\det(L_i,L_j)\rvert^{-1}$. [ShiftReweight](../Entangled/ShiftReweight.lean) constructs the reweighted input $S=mU/(w_aw_b)$ and Schur controls. [WindowMeasure](../Entangled/WindowMeasure.lean) puts $m$, the shift density and $t^{-1}$ into one measure. |
| §6.1 | [EnlargedDensity](../Entangled/EnlargedDensity.lean) normalizes $G_t(v)=\tfrac52t^{-1}(1+\lvert v\rvert/t)^{-6}$ and dominates the Gaussian moments. [EnlargedWeak](../Entangled/EnlargedWeak.lean), [EnlargedExcess](../Entangled/EnlargedExcess.lean) and [ShiftAxis](../Entangled/ShiftAxis.lean) supply the one-dimensional weak estimate and its two logarithmic applications. |
| §6.1 | [ShiftCone](../Entangled/ShiftCone.lean), [ConeVariation](../Entangled/ConeVariation.lean) and [EdgeVariation](../Entangled/EdgeVariation.lean) control the moving weights. [ShiftBudget](../Entangled/ShiftBudget.lean) proves the fixed-scale excess and global integrated variation bounds with respective factors $4(80H)^2$ and $8(80H)^2$ multiplying $s_0/\lvert\det(L_a,L_b)\rvert$ at a least-area edge $ab$. The factor $t$ in the scaled derivatives cancels against $dt/t$. |
| §4.3 | [Moving weights](section43.md) gives the checked scalar, resolvent and trace-log estimates. It covers the fixed-scale endpoints, the two weight derivatives, Young’s inequality for the trace logarithm and the scale integral of the residual errors with the supremum over shifts. |
| §6.2 | [ShiftHeat](../Entangled/ShiftHeat.lean), [ShiftGrowth](../Entangled/ShiftGrowth.lean) and [EnlargedCells](../Entangled/EnlargedCells.lean) control Gaussian cells, their centre and scale derivatives and the signed mass at the changed row variance. |
| §6.2 | [ShiftChain](../Entangled/ShiftChain.lean) proves cancellation for differentiable functionals of finite mass arrays with weights held fixed. [ShiftScalar](../Entangled/ShiftScalar.lean) proves the scalar Hessian identity and the zero column Hessian. |
| §3 | [WindowGraph](../Entangled/WindowGraph.lean) implements the weighted integral, nonadjacent pair reduction and choice of least-area edge. [WindowTriangle](../Entangled/WindowTriangle.lean) handles exterior spectral summation under measurable bounds for six full star Hessian terms. |

## 4. Remaining work in proof order

1. **Connect the fixed-weight and moving-weight formulas in §6.2.** For the resolvent, the iterated weight and measure derivatives are now controlled in the original kernel coordinates. Still identify the full mass Hessian, including mixed entries, with the coefficients required by the fixed-weight heat identity. For trace logarithms use the row and column identifications in [MoveTraceWindow](../Entangled/MoveTraceWindow.lean). The four results there handle positive grid size and the regular points supplied by [MoveScalarRegular](../Entangled/MoveScalarRegular.lean).
2. **Integrate the heat identity, §6.2.** Pass from the fixed-weight identities to the actual varying weights. Establish the required almost-everywhere chain rules, integrable domination, absolute continuity in scale and integration by parts in the centre and shift variables. Supply the resulting differential inequality and endpoints to `heat_increment` in [Summation.lean](../Entangled/Summation.lean).
3. **Prove (2.6) and (2.7).** Bound the auxiliary single-edge column Hessians at matching weights and variances, then absorb the mixed column terms. Change the row variance from $2t^2$ to $t^2$. Apply the Hessian comparison and resolvent recovery with $\delta=(2K)^{-4}$ and $K=4/\tau^2$. For every nonempty star and every allowed one- or two-group partition, obtain the integrated Hessian estimate with $S/K$. Obtain the integrated row-square estimate with the original $S$. No power of $K$ may survive in the final bound.
4. **Apply the vertex estimates to all graph configurations, §3.** Deduce the row square with exterior weight $|S|$, separating its endpoints into different groups if both are neighbours. Identify unprojected Hessians after dropping unused coordinates and establish the necessary measurability. Use `WindowData.exterior_from_log` for an exterior distinguished edge. Construct the incidence data of [LargeBound.lean](../Entangled/LargeBound.lean) for both the internal and one-endpoint cases and bound their integrated costs. `WindowData.VertexTests` still asks for the reweighted graph bound in its triangle clause.
5. Apply `realWindows_of_vertex_tests`, choose common constants and discharge `GaussianBound`. Remove the Gaussian premise from the independent specification and solution, then repeat the full build, axiom and Comparator checks on the unconditional statement.

## Sources and reuse

The base is the same author's earlier project revision `94c93c1b70c447f17277b9004d08dab8fbed470a`. The continuous reduction, finite-grid interpolation, matrix estimates and graph arguments are reused from it. The regularization calculation in `WindowTriangle` adapts that revision's `GridExterior` proof. The segment averaging argument follows the currying approach in Mathlib's `Analysis/Calculus/SmoothSeries`. The development also uses Mathlib's Schwartz space, Fourier inversion, derivative transforms, Gaussian characteristic function, Vitali covering, Rademacher theorem, layer-cake integration and finite-product integral results. See the imports and module comments for the individual dependencies.
