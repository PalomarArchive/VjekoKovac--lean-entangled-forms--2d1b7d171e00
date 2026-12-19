# §4.3. Moving weights on the finite Gaussian grid

The continuous estimates have three parts. The first bounds the functional at each boundary scale. The second differentiates the weighted functional. The third differentiates its first measure variation. All three are needed because the functional and its first variation occur in different integrations by parts in §6.2.

## Domain and conventions

Use the real-table reduction in [the main proof guide](proof.md). The graph has finitely many vertices and edges, is simple and has transverse forms on each edge. Each real edge table on the finite square mesh has absolute value at most one, vanishes off its prescribed support and is extended by zero. Some APIs use the real parts of complex tables and dominate them by the complex modulus. The grid includes the exterior cell. Take a positive box radius, $`t \gt 0`$, any shift $`y\in\mathbb{R}^V`$, $`p_i=L_i z+y_i`$ and independent $`1\le\alpha_i\le2`$. The estimates are uniform in these parameters.

At a least-area edge $`ab`$, write $`s_0,s_{\ast}`$ for the least and greatest support areas, both positive. Put $`\tau=s_0/(2s_{\ast})`$, $`K=4/\tau^2`$ and $`H=\log(4s_{\ast}/s_0)`$. The upper bound on the normalizer is $`m\le1`$. The lower bounds are $`m\ge\tau`$ and $`w_a,w_b\ge\tau/2`$. In the Lean code `M` denotes the normalizer $`m`$ and the natural number `m` in a grid index is a mesh parameter.

The mass $`\nu_i`$ of a cell is its Gaussian integral at variance $`\alpha_i t^2`$, and $`\bar{\nu}_i`$ uses $`\tfrac{5}{2}t^{-1}(1+|x-p_i|/t)^{-6}`$. The insertion $`Z_i`$ is the Gaussian cell average of $`(x-p_i)/(\alpha_i t)`$. Both the exterior cell and the interior cells are included. Put $`D=4^8`$. The checked domination is $`(1+Z_i^2)\nu_i\le D\bar{\nu}_i`$. On inactive vertices set $`w_i=m`$, so $`\gamma_i=w_i/m`$ always gives $`\mu_i=\gamma_i\nu_i`$. The original distinguished kernel is $`S=mU_{ab}/(w_aw_b)`$. Only the bounded product uses $`S/K`$.

The weight parameter $`s`$ varies the normalizer and the endpoint weights. The reference measures and all $`Z_i`$ stay fixed. For a measure parameter $`u`$, vary $`\mu_i`$ to $`(1+uZ_i)\mu_i`$ and write $`A_i,Q_{ii}`$ for the first and second derivatives of $`E`$ at $`u=0`$. All derivatives below are evaluated at $`s=0`$. Define

```math
\begin{gathered}
e=\frac{|\dot{m}|+\sum_{j=a,b}\sum_x\bar{\nu}_j(x)|\dot{w}_j(x)|}{m},\\
B=m-\tau+\sum_{j=a,b}\sum_x\bar{\nu}_j(x)(w_j(x)-\tau/2).
\end{gathered}
```

[MoveWeights](../Entangled/MoveWeights.lean) proves the cancellation of $`w_j`$ in the logarithmic speed integrated against $`\gamma_j\bar{\nu}_j`$. [MoveCone](../Entangled/MoveCone.lean) constructs the actual affine rays in time and the two centres, with each component bounded by $`t`$ in magnitude. It proves $`|\dot{m}|/m+|\dot{w}_i|/w_i\le8`$ and $`me\le t\,\mathrm{coneMotion}`$. [MoveScalarRegular](../Entangled/MoveScalarRegular.lean) gives almost every positive scale, then every shift, then almost every centre, simultaneously for all such velocities.

## Boundary scales

Let $`j_f=|\det(L_i,L_j)|^{-1}`$ for $`f=ij`$. Define

```math
\mathcal{B}=80^2\sum_{e,f\in E}\big(4(1+D^2+D)j_e+j_f\big)s_0H^2.
```

This is `allEdgeBudget G L` times `restrictedCost 2 (areas n m S)`. The fixed-scale integral over $`z`$ of $`mE`$ is bounded as follows. The log bounds also control absolute values.

| Functional | Upper bound | Declaration in `ContinuousGrid.WindowData` |
| --- | --- | --- |
| Scalar energy on an ordinary edge, either orientation | $`D\mathcal{B}`$ | [scalar_endpoint](../Entangled/MoveScalarWindow.lean) |
| Resolvent on the distinguished edge, with $`d`$ ordinary arms, either orientation | $`2D^{d+1}\mathcal{B}`$ | [resolvent_endpoint](../Entangled/MovePathWindow.lean) |
| Trace logarithm on one nonempty incident block | $`c_\delta\mathcal{B}`$ | [star_endpoint](../Entangled/MoveEdgeStar.lean) |
| Trace logarithm on two nonempty incident blocks with a common row | $`2c_\delta\mathcal{B}`$ | [join_endpoint](../Entangled/MoveEdgeStar.lean) |

Here $`c_\delta=(3+2(1+2D^{|E|+1})^2)D^{|E|+1}\log(2/\delta)`$ and $`0 \lt \delta\le1/2`$. [MoveEdgeIntegral](../Entangled/MoveEdgeIntegral.lean) gives absolute integrability and ordinary integral versions for the trace logarithm. The resolvent endpoints use $`0\le\lambda D^2\le1/4`$. The scalar and resolvent estimates use nonnegative integrals.

The local charge in [edgeHS_cone](../Entangled/MoveEdgeBudget.lean) is $`(1+D^2+D)B`$ plus $`\tau`$ times the original Gaussian edge energy. This follows by splitting off the weight floors, then integrating the other coordinate first. Projection gives the area bound since $`\tau s_f\le s_0/2`$. In the resolvent case the distinguished edge cancels against the two endpoint densities before projection. For real data the absolute value gives equality in that cancellation. For the real part of complex data it gives domination by the modulus.

## Weight derivatives

With $`\ell=\log(2/\delta)`$ for the trace logarithm and $`\ell=1`$ otherwise, the estimates have the form

```math
|\partial_s(mE)|\le C\ell me,\qquad
|\partial_s(mA_i)|\le Cm(\ell e+\sqrt{\ell eQ_{ii}}).
```

The first two cases give a bound for the mixed derivative by $`Cme`$ alone. The following constants and domain restrictions specify the checked versions.

### Scalar

For a fixed kernel $`|F|\le1`$ the energy is $`\sum_b\mu_i(b)(\sum_a\mu_r(a)F(a,b))^2`$. Expanding both row occurrences and the column gives coefficients $`4(2D)^3`$ and $`12(2D)^3`$ for the two derivatives. The varied vertex is arbitrary. See [Weights.scalar_motion](../Entangled/MoveScalarWeights.lean) and [scalar_cone_ae](../Entangled/MoveScalarCone.lean).

### Resolvent

Use the cell matrices $`S,C`$ with square roots of the base measures included, $`X=SS^{\mathsf{T}}`$, $`Y=CC^{\mathsf{T}}`$ and $`E_\lambda=\mathrm{tr}(YX(I-\lambda X)^{-1})`$. The motion estimate uses $`0 \lt \lambda D^2\le1/4`$. The auxiliary arms avoid both endpoints, as follows from simplicity for ordinary incident edges. Their product may be empty.

An inverse identity sums the alternating paths under the Schur bounds. For the two endpoints $`i,j`$ in the chosen orientation, set $`a=w_i(0)/w_i(s)`$ and $`b=w_j(s)/w_j(0)`$. Solve

```math
(\mathrm{diag}(b)-\lambda S^{\mathsf{T}}\mathrm{diag}(a)S)W=S^{\mathsf{T}} C.
```

At $`u=0`$ the weighted energy equals $`m(0)\langle W,S^{\mathsf{T}}C\rangle_{\mathrm{HS}}`$ near zero. [MoveResolventScale](../Entangled/MoveResolventScale.lean) proves the change of coordinates, [MovePathBound](../Entangled/MovePathBound.lean) controls the solution by Schur estimates, and [cone_resolvent_entries](../Entangled/MoveResolventCone.lean) transfers differentiability and both bounds back to the original varying kernel and measures. The corresponding perturbed identity holds for all $`s`$ near zero and, for each such $`s`$, all $`u`$ near zero. This suffices for the iterated derivative. With $`d`$ ordinary arms the two coefficients multiplying $`me`$ are $`P`$ and $`6P`$, where

```math
P=(16D^2)^2(2D+2\lambda D)(d+1)(2D)^d.
```

No factor of $`K`$ occurs. Use one nonzero insertion to obtain the variation at a single vertex.

### Trace logarithm

For the bounded product matrix $`J`$, put $`\Phi_\delta(J)=\mathrm{tr}\,\phi_\delta(JJ^{\mathsf{T}})`$ with $`\phi_\delta(x)=(x+\delta)\log(1+x/\delta)-x`$. The marked edge uses one factor $`1/K`$ in total. The column selected for insertion can differ from the marked column. An absent vertex contributes zero on that block. Transposition handles the row. [MoveStarGrid](../Entangled/MoveStarGrid.lean) identifies the initial matrix with the one in the endpoint estimate. [MoveTraceFrechet](../Entangled/MoveTraceFrechet.lean) establishes smoothness to order two under the displayed Gram hypotheses. The proof differentiates a resolvent integral and uses the two supporting inequalities for the trace potential, so it also covers repeated eigenvalues.

For a block of $`d`$ arms take $`R=1+2D+(d+1)(2D)^d+8+8d`$. For a concatenation add the two values of $`R`$. Write $`A_R=(R^2+4R)(3+2R^2)R`$ and $`B_R=12R^3(3+2R^2)`$. The exact estimates [Test.plain and Test.mixed](../Entangled/MoveStarError.lean) are

```math
|\partial_s(mE)|\le A_R\ell me,\qquad
|\partial_s(mA_i)|\le A_R\ell me+m\sqrt{B_R\ell eQ_{ii}}.
```

The localized log estimates and the polarized Gram Hessian control the two terms separately. [MoveTraceCone](../Entangled/MoveTraceCone.lean) and [MoveTraceMotion](../Entangled/MoveTraceMotion.lean) identify the measure derivatives with the Gaussian chain rule’s $`A_i,Q_{ii}`$ at positive cell masses. [MoveTraceWindow](../Entangled/MoveTraceWindow.lean) specializes the identification to the row and column of a single block and of a concatenation.

## Integrated errors and the next step

Let $`\mathcal{I}(R)=\int_0^\infty\sup_y\int_{\mathbb{R}^2}R(t,z,y)\,dz\,dt/t`$, using Lean's nonnegative integral. The supremum is taken separately at each scale. For scalar and resolvent take $`R=|\partial_s(mE)|+|\partial_s(mA_i)|`$. For the trace logarithm take $`k\ge0`$ and use the positive part of

```math
|\partial_s(mE)|+k|\partial_s(mA_i)|-\tfrac{1}{2} mQ_{ii}.
```

Young's inequality gives this last bound even when $`Q_{ii}=0`$.

| Result | Bound on $`\mathcal{I}(R)`$ |
| --- | --- |
| [scalar_cone_errors_sup](../Entangled/MoveScalarCone.lean) | $`8\mathcal{B}\cdot16(2D)^3`$ |
| [resolvent_cone_errors_sup](../Entangled/MovePathIntegral.lean) | $`8\mathcal{B}\cdot7P`$ |
| [log_cone_errors_sup](../Entangled/MoveStarWindow.lean) | $`8\mathcal{B}\cdot((1+k)A_R+k^2B_R/2)\ell`$ |

These are upper bounds for nonnegative errors. Arbitrary choices of shift or velocity need no additional measurability assumption for the majorization. [Section 6.2](section62.md) proves the signed integrability, differentiation and integration by parts on the positive-variance grid. The [§3 argument](section3.md) applies the resulting vertex estimates.
