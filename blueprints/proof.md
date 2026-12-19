# Proof of the continuous graph bound

The [main theorem](../README.md#main-theorem) is `Entangled.continuous_graph_bound` in [Solution.lean](../Solution.lean). The finite-grid argument proves the needed Gaussian estimate in [GraphConclusion](../Entangled/GraphConclusion.lean). [GeneralKernels](../Entangled/GeneralKernels.lean) transfers it to arbitrary Schwartz families with joint Borel evaluation. [GraphCompletion](../Entangled/GraphCompletion.lean) gives the full completed Lebesgue statement. The [specification](../Challenge.lean) states the conclusion directly without a Gaussian premise.

The section labels in the Lean comments identify parts of the argument. §§2.1–2.3 cover edge projections, reweighting and vertex tests. [§3](section3.md) combines the tests on the graph. §§4.1–4.2 develop the scalar and matrix energies, and [§4.3](section43.md) controls their variation. §5 concerns auxiliary dyadic estimates. In the continuous argument, §6.1 bounds the weights, [§6.2](section62.md) proves the vertex tests and §6.3 transfers the Gaussian estimate to general kernels. The table in Part 3 below connects these labels to the implementation.

## 1. The real-table estimate

Write $`g_s(x)=(2\pi s)^{-1/2}\exp(-x^2/(2s))`$, $`h_s=\sqrt{s}\,g'_s`$, and

```math
H_t^P(v)=\prod_{i\in P}h_{t^2}(v_i)\prod_{i\notin P}g_{2t^2}(v_i).
```

For integers $`n\ge1`$ and $`j\ge0`$, split each axis of $`[-n,n)^2`$ into $`2^j`$ equal half-open intervals. Use arbitrary real tables $`U_e`$ bounded in absolute value by one, vanishing off prescribed nonempty cell sets $`S_e`$. Let $`F_e`$ be the corresponding step functions, extended by zero. Define

```math
\begin{gathered}
s_e=|S_e|(2n/2^j)^2,\quad s_0=\min_e s_e,\quad s_{\ast}=\max_e s_e,\\
\tau=s_0/(2s_{\ast}),\quad H=\log(2/\tau).
\end{gathered}
```

[real_graph_windows](../Entangled/GraphConclusion.lean) proves that $`c=4`$, $`k=5`$ and the coefficient $`M`$ defined by `WindowData.graphCoeff G L` work simultaneously for all selected sets, tables, prescribed supports, $`\beta \gt 1`$ and $`0 \lt a\le b`$ in

```math
\begin{aligned}
&2^{-N/2}\int_{(a,b]}\int_{\mathbb{R}^V}\int_{\mathbb{R}^2}
\left|\int_{\mathbb{R}^V}\mathcal{F}(x) H_t^P(x-Lz-y)\,dx\right|
dz\,\prod_i g_{\beta t^2}(y_i)\,dy\,\frac{dt}{t}\\
&\qquad\le M(1+\beta)^c s_0 H^k.
\end{aligned}
```

This is exactly the finite-table assertion in [RealWindows.lean](../Entangled/RealWindows.lean), written here before replacing the inner integral by the finite sum. Lean stores the tables as complex entries with zero imaginary part. Support sets may strictly contain the nonzero cells.

The factor $`2^{-N/2}`$ divides **all** vertex multipliers by $`\sqrt{2}`$, including the inactive ones. The exterior cell has index zero and contributes to the probability and cancellation identities. Its padded edge inputs vanish. `shiftMass_mul_mask`, `shiftMask_cancel`, `shiftTable_eq` and `unitShiftTable_scales` in [ShiftCells.lean](../Entangled/ShiftCells.lean) prove the exact conversion. `complex_shift_of_real` in [RealShift.lean](../Entangled/RealShift.lean) costs at most $`2^{|E|}`$ and preserves the prescribed sets.

## 2. Why this suffices for arbitrary Schwartz families

The series construction below is unconditional. It is independent of the graph estimate.

1. For a fixed admissible kernel, cancellation in coordinate $`i`$ gives $`\widehat{\varphi}(\xi)=0`$ when $`\xi_i=0`$. [ShiftForward.lean](../Entangled/ShiftForward.lean) proves this with the negative Fourier phase, transporting product coordinates to Euclidean space by a volume-preserving map.
2. Divide on the Fourier side to factor out the selected frequencies. If $`f(x)=0`$ when $`x_i=0`$, let $`A_i(u)x`$ replace $`x_i`$ by $`ux_i`$ and put $`g(x)=\int_0^1\partial_i f(A_i(u)x)\,du`$. Then $`x_i g(x)=f(x)`$. Near the hyperplane the segment estimate controls all derivatives. For $`|x_i|\ge1`$, rescale the coordinate and use a fixed smooth extension of the reciprocal near one. [Division.lean](../Entangled/Division.lean) proves a finite-seminorm estimate for the quotient. [MixedDivision.lean](../Entangled/MixedDivision.lean) iterates this argument, retaining the remaining zeros. Thus $`\widehat{\varphi}(\xi)=(\prod_{i\in P}2\pi\mathrm{i}\xi_i)\psi(\xi)`$ for a Schwartz function $`\psi`$.
3. [ShiftSymbol.lean](../Entangled/ShiftSymbol.lean) computes $`q=\widehat{H}_1^P`$ and proves $`\widehat{H}_t^P(\xi)=q(t\xi)`$. Take a smooth compactly supported cutoff $`\chi`$ equal to one near zero, $`\chi_0=\chi`$ and $`\chi_j(v)=\chi(v)-\chi(2v)`$ for $`j \gt 0`$. The coefficient $`b_j(v)=\chi_j(v)\widehat{\varphi}(2^jv)/q(v)`$ is defined by the cancelled formula even at zeros of $`q`$. [SymbolPiece.lean](../Entangled/SymbolPiece.lean) gives $`2^{-j}`$ decay in any fixed finite rectangle of Schwartz seminorms. [SymbolBounds.lean](../Entangled/SymbolBounds.lean) makes both the order and the constant uniform in $`P`$ by finiteness.
4. For $`t_j=2^{-j}T`$ the partial sums of $`q(t_j\xi)b_j(t_j\xi)`$ eventually agree with $`\widehat{\varphi}(T\xi)`$ at each frequency. [ShiftDecay.lean](../Entangled/ShiftDecay.lean) controls the rescaled inverse transforms by a summable envelope. [FrequencyLimit.lean](../Entangled/FrequencyLimit.lean) proves the spatial identity using Fourier uniqueness and absolute summability of the convolution norms in $`L^1`$.

```math
T^{-N}\varphi(\cdot/T)
=\sum_{j\ge0} H_{t_j}^P \ast
       \left(t_j^{-N}\check{b}_j(\cdot/t_j)\right).
```

5. [SpatialSeries.lean](../Entangled/SpatialSeries.lean) justifies insertion against bounded graph inputs, translation by $`Lz`$, Fubini and the integrated series. The coefficients can be chosen for each fixed $`z,T`$. Only their common majorant is used in the outer integrals. Theorems `Transfer.spatialSeries_controlled` and `Transfer.expansion_bounded` in [GeneralKernels.lean](../Entangled/GeneralKernels.lean) quantify the finite-seminorm dependence before choosing the family.
6. Fix one positive integer $`A \gt c`$. The majorant is dominated by a mixture of shifted Gaussians with density factor $`\beta^{-A}d\beta/\beta`$ on $`(1,\infty)`$. [Transfer.lean](../Entangled/Transfer.lean) sums the positive terms by Tonelli and scale invariance. The geometric sum is 2 and the variance factor is at most $`2^c/(A-c)`$. Consequently the restricted cost still has the form $`C_B s_0 H^k`$. This argument needs no claim about the point mass at $`\beta=0`$.
7. [GridTransfer.lean](../Entangled/GridTransfer.lean) applies this argument to the tables before invoking [ContinuousGrid.lean](../Entangled/ContinuousGrid.lean). Interpolate on the finite measured space of cells, take sample limits on bounded squares, exhaust the plane and then exhaust the positive scale axis. This gives every complex input in the full Hölder range. No arbitrary-input expansion is needed.

## 3. Proof of the Gaussian estimate

The local graph identity moves the scalar normalizer into the outer measure. The two vertex estimates apply to the resulting finite operators at each choice of support sets.

| Proof stage | Checked result |
| --- | --- |
| §§2.1–2.2 | [ShiftProjection](../Entangled/ShiftProjection.lean) proves the edge projection with Jacobian $`\lvert\det(L_i,L_j)\rvert^{-1}`$. [ShiftReweight](../Entangled/ShiftReweight.lean) constructs the reweighted input $`S=mU/(w_aw_b)`$ and Schur controls. [WindowMeasure](../Entangled/WindowMeasure.lean) puts $`m`$, the shift density and $`t^{-1}`$ into one measure. |
| §6.1 | [EnlargedDensity](../Entangled/EnlargedDensity.lean) normalizes $`G_t(v)=\tfrac{5}{2}t^{-1}(1+\lvert v\rvert/t)^{-6}`$ and dominates the Gaussian moments. [EnlargedWeak](../Entangled/EnlargedWeak.lean), [EnlargedExcess](../Entangled/EnlargedExcess.lean) and [ShiftAxis](../Entangled/ShiftAxis.lean) supply the one-dimensional weak estimate and its two logarithmic applications. |
| §6.1 | [ShiftCone](../Entangled/ShiftCone.lean), [ConeVariation](../Entangled/ConeVariation.lean) and [EdgeVariation](../Entangled/EdgeVariation.lean) control the moving weights. [ShiftBudget](../Entangled/ShiftBudget.lean) proves the fixed-scale excess and global integrated variation bounds with respective factors $`4(80H)^2`$ and $`8(80H)^2`$ multiplying $`s_0/\lvert\det(L_a,L_b)\rvert`$ at a least-area edge $`ab`$. The factor $`t`$ in the scaled derivatives cancels against $`dt/t`$. |
| §4.3 | [Moving weights](section43.md) gives the checked scalar, resolvent and trace-log estimates. It covers the fixed-scale endpoints, the two weight derivatives, Young’s inequality for the trace logarithm and the scale integral of the residual errors with the supremum over shifts. |
| §6.2 | [ShiftHeat](../Entangled/ShiftHeat.lean), [ShiftGrowth](../Entangled/ShiftGrowth.lean) and [EnlargedCells](../Entangled/EnlargedCells.lean) control Gaussian cells, their centre and scale derivatives and the signed mass at the changed row variance. |
| §6.2 | [ShiftChain](../Entangled/ShiftChain.lean) proves cancellation for differentiable functionals of finite mass arrays with weights held fixed. [ShiftScalar](../Entangled/ShiftScalar.lean) proves the scalar Hessian identity and the zero column Hessian. |
| §6.2 | [Differentiation on the centre plane](section62.md) proves the signed heat inequality, separates the mixed columns and recovers both vertex tests. [PlaneVertex](../Entangled/PlaneVertex.lean) gives one finite-sum statement for every nonempty incident family. |
| §3 | [From vertices to graphs](section3.md) explains the pair case, all three positions of the distinguished edge on a triangle, the removal of unused coordinates and the common constant. [GraphConclusion](../Entangled/GraphConclusion.lean) supplies both clauses of `WindowData.VertexTests`. |

## 4. Completing the estimate

1. **Graph configurations.** [GraphPair](../Entangled/GraphPair.lean) gives the nonadjacent-pair bound. [GraphBands](../Entangled/GraphBands.lean) and [GraphCharge](../Entangled/GraphCharge.lean) give the bounds for exterior and incident triangles. [GraphReorder](../Entangled/GraphReorder.lean) chooses the required labelling without altering the input order.
2. **Uniformity.** The maximum of the pair and incident-triangle coefficients also bounds the exterior triangle. Apply `realWindows_of_vertex_tests` in [WindowGraph](../Entangled/WindowGraph.lean). The resulting `gaussian_bound` needs only the transverse forms and the graph. The selected set and all data appear after the constants.
3. **General kernels and inputs.** [Solution](../Solution.lean) uses `theoremTwo_of_real_windows` with this proof. The steps in Part 2 give a finite seminorm order independent of the family. The constant may depend on $`G,L,p`$ and the common bound for the indicated finite set of seminorms.
4. **Lebesgue measurable evaluation.** [GraphCompletion](../Entangled/GraphCompletion.lean) applies Fubini to obtain measurable versions on a countable dense set of spatial arguments. Outside one null set of parameter pairs $`(T,z)`$ these versions agree with the original evaluations on the entire dense set. Keep the whole Schwartz function on a Borel set of full parameter measure and replace it by zero elsewhere. Spatial continuity gives joint Borel evaluation, and both cancellation and the given seminorm bounds are preserved. The two families agree as functions for almost every parameter pair, so the two nested costs agree. The lemmas `measurable_centers` and `measurable_scales` ensure the outer integrals have their Lebesgue meaning.

The spelling `TheoremTwoAE` refers to completion of joint measurability. The inequality is uniform over all admissible families. The proof does not impose any exception on the seminorm or cancellation assumptions at positive scales.

## Reuse and dependencies

The base is the same author's earlier project revision `94c93c1b70c447f17277b9004d08dab8fbed470a`. The continuous reduction, finite-grid interpolation, matrix estimates and graph arguments are reused from it. The regularization calculation in `WindowTriangle` adapts that revision's `GridExterior` proof. The segment averaging argument follows the currying approach in Mathlib's `Analysis/Calculus/SmoothSeries`. The development also uses Mathlib's Schwartz space, Fourier inversion, derivative transforms, Gaussian characteristic function, Vitali covering, Rademacher theorem, layer-cake integration and finite-product integral results. See the imports and module comments for the individual dependencies.
