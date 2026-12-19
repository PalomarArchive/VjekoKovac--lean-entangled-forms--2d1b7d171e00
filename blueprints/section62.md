# Differentiation on the centre plane

This step proves both vertex estimates of §2.3 on the finite grid. The Lean results are [star_test and join_test](../Entangled/PlaneScaleRows.lean) and [vertex_test](../Entangled/PlaneVertex.lean) in `Entangled.ContinuousGrid.WindowData`. Their hypotheses contain no graph estimate, heat bound or regularity assumption on the moving weights. The [graph argument in §3](section3.md) combines them for all selected pairs and triangles.

## Data and normalization

Fix finite vertex and edge types, a simple graph $`G`$ with distinct ordered endpoints and a linear form $`L_i`$ on $`\mathbb{R}^2`$ for every vertex. Assume $`\det(L_i,L_j)\ne0`$ for every edge $`ij`$. Choose a set $`P`$ and a row $`r\in P`$. No selection hypothesis on the other vertices is needed here. All stars and their partitions are fixed before integration.

Use a positive integer $`n`$ and any $`q=m+1\ge1`$ equal intervals on $`[-n,n)`$, with the complement as one extra cell. Write $`\mathcal{X}`$ for this finite set of cells. Real tables have absolute value at most one, are supported in prescribed sets of cell pairs and are zero on the exterior. Let $`s_e`$ be the area of the prescribed cells, $`s_0=\min s_e \gt 0`$ and $`s_{\ast}=\max s_e`$. The nonempty edge set has a chosen minimizing edge $`e_0=ab`$. Put

```math
\tau=s_0/(2s_{\ast}),\qquad K=4/\tau^2,\qquad
H=\log(2/\tau)=\log(4s_{\ast}/s_0).
```

[WindowData](../Entangled/WindowGraph.lean) requires $`0 \lt \tau\le1`$ and the estimates assume the displayed identity for $`\tau`$. The supports can strictly contain the nonzero entries. The bounds hold for $`0 \lt t_0\le t_1`$ and **every $`\beta \gt 0`$**. The transfer in §6.3 uses only $`\beta \gt 1`$. No estimate at zero shift variance is required.

Take $`z\in\mathbb{R}^2`$, $`y\in\mathbb{R}^V`$, $`p_i=L_i z+y_i`$ and $`t\in(t_0,t_1]`$. Write $`m_c`$ for the scalar normalizer of the cone weights to distinguish it from the grid index. The measure `D.law` and the original local masses are

```math
\begin{gathered}
d\Lambda=m_c\,dz\,\prod_i g_{\beta t^2}(y_i)\,dy\,\frac{dt}{t},\\
\mu_i(x)=\gamma_i(x)\int_x g_{2t^2}(v-p_i)\,dv .
\end{gathered}
```

Here $`x`$ is a cell, $`\gamma_a=w_a/m_c`$, $`\gamma_b=w_b/m_c`$ and the other $`\gamma_i`$ equal one. The local kernels $`M_e`$ are the original real tables except for $`S=m_c U_{e_0}/(w_aw_b)`$ at $`e_0`$. An arm is transposed if its row is the second endpoint. The signed row mask used below is

```math
d_r(x)=\frac{\int_x h_{t^2}(v-p_r)\,dv}
 {\sqrt{2}\int_x g_{2t^2}(v-p_r)\,dv}.
```

Thus it is the unnormalized cell mask divided by $`\sqrt{2}`$. Each quadratic expression below is half its value with the raw mask. For the graph, [shiftTable_unit](../Entangled/ShiftCells.lean) restores $`(\sqrt{2})^{|V|}`$ because every vertex mask is normalized.

## The two estimates

Let $`I`$ be the neighbours of any nonempty family of distinct incident edges at $`r`$. An `IncidentBlock` is an arbitrary finite indexing of these edges. Simplicity ensures distinct neighbours. The first estimate uses $`B_{ri}=M_{ri}`$ except that the distinguished kernel becomes $`S/K`$. For a group $`A\subseteq I`$ take the matrix

```math
J_A(x,y)=\sqrt{\mu_r(x)}
  \prod_{i\in A}\left(B_{ri}(x,y_i)\sqrt{\mu_i(y_i)}\right) .
```

Take $`J=J_I`$ or $`J=[J_A\ J_{I\setminus A}]`$ for two nonempty groups. With $`0 \lt \delta\le1/2`$ and $`\ell=\log(2/\delta)`$ the sharpened form of the first estimate in [PlaneScaleRows](../Entangled/PlaneScaleRows.lean) is

```math
\begin{aligned}
&\int b^\delta_{J^{\ast}J}(J^{\ast}\operatorname{diag}(d_r)J)\,d\Lambda\\
&\qquad\le C_R(1+\beta)^3\ell^2 s_0H^2 \le C_R(1+\beta)^4 s_0(H+\ell)^4.
\end{aligned}
```

Here $`b^\delta`$ is the trace-log Hessian in [Matrix](../Entangled/Matrix.lean) and $`C_R`$ is [rowCoeff](../Entangled/PlaneScaleRowCost.lean). The second estimate uses the original $`S`$ in the actual graph table. With $`M_{ri}`$ in row-first order it reads

```math
\begin{aligned}
&\int\sum_{y\in\mathcal{X}^I}
 \left(\prod_{i\in I}\mu_i(y_i)\right)
 \left(\sum_{x\in\mathcal{X}}\mu_r(x)d_r(x)
                    \prod_{i\in I} M_{ri}(x,y_i)\right)^2\,d\Lambda\\
&\qquad\le C_V(1+\beta)^4 s_0 H^5 .
\end{aligned}
```

The real-integral versions [star_hessian_integral, join_hessian_integral and vertex_integral](../Entangled/WindowVertex.lean) include nonnegativity and integrability. [WindowHessian](../Entangled/WindowHessian.lean) uses the continuous polarized resolvent formula, so measurability requires no eigenvector choices.

The integrand of the second test is exactly [starSquare](../Entangled/PlaneStarSum.lean) using [rowSum](../Entangled/PlanePeel.lean). The constant [vertexCoeff](../Entangled/PlaneVertexCost.lean) is the maximum of the following three expressions. They depend only on $`G,L`$. No inverse power of $`\tau`$ occurs.

| Case | Constant | Proof |
| --- | --- | --- |
| One ordinary edge | `scalarCoeff G L / 2` | [scalar_test](../Entangled/PlaneScalar.lean) |
| Several ordinary edges | $`12(4^8)^{\lvert E\rvert+1}\cdot169 C_R`$ | [bounded_pair_test](../Entangled/PlaneBoundedPair.lean) |
| Star containing $`S`$ | `recoveryCoeff G L recoveryLimit` | [exceptional_test](../Entangled/PlaneRecovery.lean) |

[PlaneSquare](../Entangled/PlaneSquare.lean) opens the normalized matrix product into the finite sum. Separating one arm uses the bijection between tuples and a single value paired with a tuple over its complement. The distinguished case allows an empty complement. [exterior_pair_test](../Entangled/PlaneBoundedPair.lean) also proves the two-block square estimate with $`|S|`$ as exterior weight when its endpoints occur in opposite blocks. This last result is useful in §3.

## Proof of the heat estimate

1. **Fix the shift density.** [PlaneScaleWindow](../Entangled/PlaneScaleWindow.lean) changes variables to $`y=tu`$. The Jacobian $`t^{|V|}`$ cancels the scale of the shift density. Write $`\rho_\beta(u)=\prod_i g_\beta(u_i)`$. In the functionals allow any fixed $`1\le\alpha_i\le2`$, with $`\mu_i`$ now built from $`g_{\alpha_i t^2}`$. Varying the reference measures leaves the weights fixed. $`A_i`$ denotes the first variation in $`\gamma_i t\partial_{p_i}g_i`$, $`P_i`$ the first variation in $`\gamma_i t^2\partial_{p_i}^2g_i`$ and $`Q_{ij}`$ the second variation in the signed directions indexed by $`i,j`$.
2. **Differentiate.** The two arguments in [PlaneTransport](../Entangled/PlaneTransport.lean) distinguish variations of cone weights from Gaussian masses. With $`\partial_w`$ denoting only the appropriate weight derivative, [time_identity](../Entangled/PlaneIdentity.lean) gives $`t\partial_t(m_cE)=\partial_w(m_cE)+m_c\sum_i(\alpha_iP_i+u_iA_i)`$. Translate $`(z,u)`$ along $`(t v_i,-\beta e_i)`$. The coefficient $`w_{ij}=L_jv_i-\beta\mathbf{1}_{i=j}`$ has $`w_{ii}=\alpha_i`$ on active vertices and $`w_{ri}+w_{ir}=0`$ on row edges. [PlaneColumnField](../Entangled/PlaneColumnField.lean) bounds the speeds. The derivative of $`m_c A_i`$ is $`\partial_w(m_c A_i)+m_c(\alpha_iP_i+\sum_j w_{ij}Q_{ij})`$. The derivative of $`\rho_\beta`$ along this translation is $`+u_i\rho_\beta`$.
3. **Justify the integrals.** [PlaneAdmissible](../Entangled/PlaneAdmissible.lean) and [PlaneRegularTransport](../Entangled/PlaneRegularTransport.lean) handle differentiability almost everywhere and absolute continuity on positive intervals. The enlarged two-cell masses in [PlaneIBPPair](../Entangled/PlaneIBPPair.lean) are integrable by edge transversality. [PlaneRegularFourth](../Entangled/PlaneRegularFourth.lean) controls derivatives of the square roots. The trace-log and resolvent estimates keep edge decay in both derivatives, using compact bounds for the matrix functions. See [PlaneColumnGrowth](../Entangled/PlaneColumnGrowth.lean), [PlaneScaleCompact](../Entangled/PlaneScaleCompact.lean) and [PlaneRareGrowth](../Entangled/PlaneRareGrowth.lean). The constants used only for integrability may depend on the tables, cutoff, window and regularization.
4. **Integrate by parts.** [PlaneIBPBalance](../Entangled/PlaneIBPBalance.lean) integrates each translated derivative to zero by translation invariance, the fundamental theorem of calculus and Fubini. [PlaneIBPTime](../Entangled/PlaneIBPTime.lean) gives the boundary difference and [PlaneIBPIntegrated](../Entangled/PlaneIBPIntegrated.lean) also proves absolute continuity of the spatial integral under its stated integrability hypotheses. The $`u_i A_i`$ and $`P_i`$ terms cancel. Hessian symmetry cancels both row-column terms. Only first derivatives of the weights occur.
5. **Bound the residual.** The pointwise excess is $`|\partial_w(m_c E)|+\sum_i (|\partial_w(m_c A_i)|-m_cQ_{ii}/2)_+`$. [PlaneCharge](../Entangled/PlaneCharge.lean) applies the §4.3 bounds, taking the supremum of the spatial integral over shifts inside the scale integral. The time variation costs at most $`1+|V|\sqrt{2\beta}`$ from the first Gaussian moment. The two boundary terms are taken in the order $`t_0`$ minus $`t_1`$. [PlaneGridHeat](../Entangled/PlaneGridHeat.lean) obtains the quantitative inequality with no dependence on the local integrability constants.

In unweighted derivative notation the signed integral controlled by this argument is

```math
\int \left(\frac{1}{2}\sum_iQ_{ii}
   +\sum_{i\ne r}\sum_{j\ne r,\ j\ne i}w_{ij}Q_{ij}\right)d\Lambda
  \le C(1+\beta)^2\ell\,s_0H^2 .
```

Each unordered mixed pair occurs in both orders. The coefficient is [scalarCoeff](../Entangled/PlaneScaleTotal.lean), [logCoeff](../Entangled/PlaneScaleLog.lean) or [rareCoeff](../Entangled/PlaneScaleUniform.lean). Set $`\ell=1`$ for the scalar and resolvent. The actual specializations are [scalar_heat](../Entangled/PlaneScalar.lean), [star_heat and join_heat](../Entangled/PlaneStars.lean), and [rare_heat_law](../Entangled/PlaneResolvent.lean).

## Separating the row

The auxiliary single-edge trace logarithm has no mixed column terms. Its bound is applied with the same weights and variances as the whole star. [PlaneRowStars](../Entangled/PlaneRowStars.lean) handles the logarithmic product, using the elementary two-term arithmetic-geometric mean inequality. The off-diagonal split subsequently bounds the ordinary product square. For the scalar test the normalized row square equals $`Q_{rr}/4`$ at the changed variance.

For the distinguished-edge resolvent take $`0 \lt \lambda\le L_0=1/(4(4^8)^2)`$. [PlaneRareWeighted](../Entangled/PlaneRareWeighted.lean) and [PlaneIBPRareUniform](../Entangled/PlaneIBPRareUniform.lean) compare mixed columns with the auxiliary test at $`\delta=(2K)^{-4}`$. The comparison uses four times the bound on one ordered coefficient. Since $`\delta K^4\le1`$ and $`\log(2/\delta)\le13H`$, the row budget is `rareRowCoeff G L` times $`(1+\beta)^4\lambda^{-1}s_0H^3`$.

Change only the row variance from $`2t^2`$ to $`t^2`$. The new Gram matrix is at most $`\sqrt{2}`$ times the original one in positive semidefinite order. The signed insertion changes sign with factor $`1/\sqrt{2}`$, cancelling the factor two from Hessian comparison. [PlaneRowRecovery](../Entangled/PlaneRowRecovery.lean) and [PlaneRowBound](../Entangled/PlaneRowBound.lean) apply the Chebyshev interpolation rule. The [degree and node bounds](../Entangled/PlaneRowSteps.lean) give degree at most $`6H`$. The sum of absolute coefficients is at most $`\cosh(\sqrt{2})`$ and inverse nodes cost at most $`108 H^2/L_0`$. [PlaneRemainder](../Entangled/PlaneRemainder.lean) bounds the remaining scaled edge. This gives the claimed $`H^5`$ for the original square.

## Scope of verification

The three vertex theorems are consequences of their displayed finite-grid data. The [verification record](../docs/verification.md) describes the earlier separate replay of these results and the Comparator check of the continuous graph bound. See [§3](section3.md) for their use in nonadjacent pairs and triangles.
