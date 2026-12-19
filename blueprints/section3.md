# From the two vertex estimates to the graph estimate

[GraphConclusion.lean](../Entangled/GraphConclusion.lean) completes §3 on the Gaussian grid. Its three results `WindowData.graph_tests`, `real_graph_windows` and `gaussian_bound` connect the vertex tests to [the general-kernel argument](../Entangled/GeneralKernels.lean).

## 1. The local graph and its parameters

Take the data of the [§6.2 guide](section62.md). Let $`N=|V|`$, let $`s_0,s_{\ast}`$ be the least and greatest prescribed areas, and fix a minimizing edge $`e_0`$. Write

```math
\begin{gathered}
\tau=\frac{s_0}{2s_{\ast}},\qquad H=\log(2/\tau),\\
K=4/\tau^2,\qquad B=4^8,\qquad M=B^{N+1}.
\end{gathered}
```

Here $`B`$ bounds each vertex mass and both Schur marginals. It is unrelated to the bound on Schwartz seminorms in the continuous graph bound. We have $`H\ge1`$, $`K\ge2`$ and $`\log K=2H`$. The normalized local masks $`\sigma_i`$ have modulus at most one. Every edge table is bounded by one except for the reweighted distinguished kernel $`S`$, which has modulus at most $`K`$. Its row and column integrals against the adjacent vertex measures are at most $`B`$. The measure $`d\Lambda`$ includes the normalizer, shift density and $`dt/t`$.

At one parameter value the graph contraction is the finite sum

```math
\mathcal{L}=\sum_{x\in\mathcal{X}^V}
  \prod_{i\in V}\big(\mu_i(x_i)\sigma_i(x_i)\big)
  \prod_{f=ij}M_f(x_i,x_j).
```

[WindowGraph](../Entangled/WindowGraph.lean) identifies its absolute integral with the desired normalized Gaussian window. The selection hypothesis gives either a nonadjacent selected pair or a selected triangle. [Common](../Entangled/Common.lean) proves this dichotomy. The final estimate for both is

```math
\int |\mathcal{L}|\,d\Lambda\le C_{G,L}(1+\beta)^4s_0H^5.
```

The graph tests work for $`\beta \gt 0`$ and $`0 \lt a\le b`$ on the scale interval $`(a,b]`$. The real-table reduction calls them for $`\beta \gt 1`$. The constants never depend on the scale window, mesh, box, supporting cells, selected set or entries.

## 2. Two nonadjacent selected vertices

If $`r,s`$ are nonadjacent, integrating first at these two vertices produces a product of two row sums. [AtomPair](../Entangled/AtomPair.lean) bounds its absolute value by the mean of their squares, retaining $`|S|`$ precisely when $`e_0`$ touches neither vertex. [GraphPair](../Entangled/GraphPair.lean) identifies these quantities with `outerRow` using probability counting measure in the two eliminated coordinates.

The list of neighbours of a row has no repetitions by graph simplicity. [GraphPairMarginal](../Entangled/GraphPairMarginal.lean) separates those coordinates from the remaining variables by a bijection. Each unused coordinate costs at most $`B`$. There are three cases in [outerRow_integral](../Entangled/GraphPairRows.lean).

- Without an exterior weight use the second vertex estimate for the whole star.
- If one endpoint of the exterior weight is absent from the neighbour list, integrate that endpoint first. The appropriate Schur marginal costs at most $`B`$.
- If both endpoints occur, separate the arm at the left endpoint from its nonempty complement. [GraphPairLocal](../Entangled/GraphPairLocal.lean) identifies the resulting weighted square with the two-block test [exterior_pair_test](../Entangled/PlaneBoundedPair.lean). Its regularization $`(2K)^{-4}`$ satisfies $`K\delta\le1`$.

The two rows have the same integrated coefficient $`C_P=M C_V`$, where $`C_V`$ is [vertexCoeff](../Entangled/PlaneVertexCost.lean). Averaging them gives `pair_test`. The single-row version also treats the two high-mode squares in §3.4.

## 3. Unused columns in the triangle Hessians

At each triangle vertex both groups contain a triangle side. The exterior variables are split between them. The pointwise spectral estimate uses all these variables, while the vertex estimates use only the actual incident arms. To compare the two matrices $`X,Y`$ on a common row space, [GraphGram](../Entangled/GraphGram.lean) uses

```math
\lVert X^{\ast}v\rVert^2\le c\lVert Y^{\ast}v\rVert^2\quad\text{for all }v,\qquad c\ge1.
```

For $`t \gt 0`$ the regularized quadratic form is the minimum over $`y`$ of
$`\lVert y\rVert^2+t^{-1}\lVert X^{\ast}(v-y)\rVert^2`$. The normal equation gives an optimizer even for singular matrices. Evaluating at the optimizer for $`Y`$ bounds the minimum for $`X`$ by $`c`$ times that for $`Y`$. Apply this in both slots of the polarized Hessian density, using transposition for the second slot, then integrate. This proves `rowHessian_gramOrder` with factor $`c^2`$.

[GraphArmsOrder](../Entangled/GraphArmsOrder.lean) proves the required quadratic-form comparison with $`c=M`$ by summing unused coordinates. [GraphArms](../Entangled/GraphArms.lean) applies the two-group test to the resulting fixed incident blocks. The corresponding charge for each ordering of the triangle is bounded by a nonnegative integrable function of integral at most

```math
C_A(1+\beta)^4s_0(H+\log(2/\delta))^4,\qquad C_A=M^2 C_R,
```

where $`C_R`$ is [rowCoeff](../Entangled/PlaneScaleRowCost.lean). [GraphMain](../Entangled/GraphMain.lean) obtains the same coefficient for the first Hessian of the high-mode argument with a single side in its first block.

## 4. Small singular values

Order the three vertices as $`r,s,t`$. The normalized matrices $`F,J,Z`$ have endpoints $`(s,r),(s,t),(r,t)`$. With an exterior distinguished edge, [AtomTriangleExterior](../Entangled/AtomTriangleExterior.lean) puts its right endpoint in the second group and keeps $`|S|`$ as a weight. Otherwise [GraphIncData](../Entangled/GraphIncData.lean) uses $`S/K`$, exterior weight one and a dummy copy of $`r`$ with mass one.

[LargeBand](../Entangled/LargeBand.lean) and [LargeSum](../Entangled/LargeSum.lean) telescope the three cuts by halving one band at a time. For a changing singular value $`l/2 \lt s_i\le l`$ and another retained singular value $`\alpha_j\le l`$, one has $`K\delta+s_i^2+\alpha_j^2\le3l^2\le12s_i^2`$ when $`K\delta\le(l/2)^2`$. [GraphSix](../Entangled/GraphSix.lean) identifies exactly six ordered Hessian terms, with coefficients $`1,M`$ repeated three times. All six involve the original bounded side matrices before truncation.

The initial cutoff $`l_0`$ is $`B`$ in the exterior case and $`B/K`$ in the other two cases. [GraphScale](../Entangled/GraphScale.lean) chooses

```math
\begin{gathered}
\delta_j=\frac{2^{-2j-2}}{K^3},\qquad
K\delta_j\le(l_0 2^{-j}/2)^2,\\
H+\log(2/\delta_j)\le10(H+j).
\end{gathered}
```

Each point has a finite terminal level, possibly depending on the point. [GraphShort](../Entangled/GraphShort.lean) bounds the telescoping terms by integrable majorants before using Tonelli. The proof never chooses a measurable basis of singular vectors. With $`G_4=\sum_{j\ge0}2^{-j}(j+1)^4`$, the coefficient after summation and any restoration of the factor $`K`$ is

```math
C_S=32 M B\cdot 3(1+M)10^4 C_A\,G_4.
```

Indeed $`H+j\le H(1+j)`$ and $`K(B/K)=B`$. [GraphBudget](../Entangled/GraphBudget.lean) enlarges $`H^4`$ to $`H^5`$. The exterior case ends here.

## 5. A triangle meeting the distinguished edge

[GraphReorder](../Entangled/GraphReorder.lean) chooses $`r`$ incident to $`e_0`$ and $`s`$ off it. In [GraphInc](../Entangled/GraphInc.lean) the factor $`K`$ is restored in $`Z`$ if $`e_0=rt`$, or in the first vertex multiplier if the edge leaves $`r`$ for an exterior vertex $`k`$. The product of the two restoration factors is exactly $`K`$. The resulting charge is the original $`\mathcal{L}`$.

Use the common threshold $`B/K`$ for the high and low modes. The formalized bound applies at any positive threshold satisfying the displayed regularization inequality and, in the internal case, the Schur bound on $`Z`$. Here $`\lVert S/K\rVert_{\mathrm{op}}\le B/K`$, so the entire normalized third matrix is retained in that case.

[LargeBound](../Entangled/LargeBound.lean) separates the first two complementary projections and, for an edge leaving the triangle, the large singular values of $`Z`$. [GraphHighIdent](../Entangled/GraphHighIdent.lean) identifies the two high-mode energies with the original row squares. At vertex $`t`$, when $`e_0`$ runs from $`r`$ to an outside vertex $`k`$, the row square retains one factor $`|S(r,k)|`$. [GraphHigh](../Entangled/GraphHigh.lean) bounds both by $`C_P(1+\beta)^4s_0H^5`$. The two Hessians at $`\delta_0`$ use [GraphMain](../Entangled/GraphMain.lean) and [GraphArms](../Entangled/GraphArms.lean). With $`A=10^4 C_A`$, [GraphCharge](../Entangled/GraphCharge.lean) obtains the coefficient

```math
C_I=4A+6M C_P+(4M+2)M C_P+4C_P+64M^2 A .
```

The last two terms can be included as nonnegative upper bounds when the extra projection is absent. [GraphWindows](../Entangled/GraphWindows.lean) adds the low-mode estimate. Thus [graphCoeff](../Entangled/GraphConclusion.lean) is $`\max(C_P,C_I+C_S)`$, chosen before any selection or window. This proves the Gaussian input to the [full continuous argument](proof.md).
