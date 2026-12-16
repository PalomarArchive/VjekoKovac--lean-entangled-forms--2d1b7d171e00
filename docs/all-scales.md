# The all-scale cases

This guide concerns the proofs in the repository. The [manuscript guide](../blueprints/proof.md) follows the argument for the general graph. The proofs below specialize the dyadic argument to scalar averages and use a separate wavelet argument for the continuous case.

## Stars and matchings

In a matching, independent integration within a box factors the local form over all edges. At least two edges have selected endpoints, because otherwise the selected set lies in one edge. Write $a_e$ for the mean of an edge input in the box, $u_e$ for the mean of its modulus, and $R_e$ for the modulus of its signed average. On restricted inputs,

$$
|a_e|\le u_e\le1,\qquad 0\le R_e\le u_e.
$$

At every active edge, whose multiplier has mean zero, subtract $a_e$ before applying Cauchy–Schwarz. This gives

$$
R_e^2\le\mathbb E_{\rm child}|a'_e-a_e|^2.
$$

Both $a_e$ and $u_e$ are martingales for the actual transition law. Each fact uses just the marginal on the two endpoints of $e$. Dependencies between different edges are allowed.

For a star, fix the value of the central coordinate. The leaves are independent inside the box. On moving to the next box condition the path law on the center digit. Every leaf retains a uniform digit by the edge marginal condition. Integrating the resulting scalar estimates over the center gives back the original tree estimate. The center sign has modulus at most one. Two selected leaves are guaranteed. The distinguished edge and the cutoff below are chosen before this conditioning.

### Why the smallest support matters

Let $m,M$ be the smallest and largest support areas, $c=m/M$, and take an edge with support area $m$. If it is active, pair it with another active edge and discard factors bounded by one. For the two means $a,b$ and the first modulus mean $u$, the potential in [Scalar.lean](../Entangled/Scalar.lean) is

$$
20(K+1)(u+c)\log\frac{u+c}{c}
 +\frac{2|a|^2}{u+c}+2(u+c)|b|^2.
$$

Here $K$ bounds the growth of $u$ in one step. The proof uses $q$ for stars and $q^{|V|}$ for matchings. The mean increment pays for the product of the responses. The entropy term controls changes of the reciprocal weights.

If the distinguished edge is inactive, keep its factor $u$ and two other responses. The running maximum $W$ of $u$, with floor $c$, dominates $u$ on every branch. Multiply both selected variances by $W$ and compensate the growth of $W$ using $W-c-u\log(W/c)$. The proof is in [ScalarWide.lean](../Entangled/ScalarWide.lean). This case is needed even on a three-edge star.

Telescoping gives the restricted bound $A m\log(4M/m)$ with $A=40(K+1)+4+2$ on matchings and $A=40(q+1)+4+2|E|$ on stars. See [ScalarMany.lean](../Entangled/ScalarMany.lean) and [Star.lean](../Entangled/Star.lean). Interpolation and the monotone limit give (1.4) for all admissible exponents. The separate proof in [TwoEdges.lean](../Entangled/TwoEdges.lean) keeps the constant one for two edges at $(2,2)$.

## Two edges and a general continuous kernel

Let the edges be $e,f$. Some selected vertex $i$ is outside $f$, and some selected vertex $j$ is outside $e$. Incidence forces them to be distinct leaves of $e,f$ respectively. Reversing an edge and swapping the corresponding input variables lets us write the edges as $(i,k)$ and $(j,l)$. The other two vertices may coincide. Reversal preserves the absolute determinant and the input norm.

First take bounded continuous $L^2$ inputs. At $(T,z)$ change variables to $x=Lz+Tv$. Write $A(v),B(v)$ for the resulting edge inputs and $\varphi(v)=\varphi_{z,T}(v)$. The input $A$ is independent of $v_j$, and $B$ of $v_i$.

### Cancellation and the one-dimensional Green function

Use $P(s)=e^{-|s|}/2$ and $W(s)=\operatorname{sgn}(s)P(s)$, taking the right-hand value at zero. Write $S_i A$ and $W_i A$ for integration against these kernels at the translated input $A(v+s e_i)$. The identities in [Green.lean](../Entangled/Green.lean) give

$$
\partial_i S_i A=W_i A,\qquad \partial_i W_i A=S_i A-A.
$$

Let $C_i A$ be $S_i A$ evaluated at $v_i=0$ and let $D_i A=S_i A-C_i A$. Define the corresponding operators for $B$ at $j$. Coordinate cancellation permits subtraction of $C_i A$ and $C_j B$ before differentiating. [GreenPair.lean](../Entangled/GreenPair.lean) proves

$$
\begin{aligned}
\int AB\varphi
&=\int D_i A\,D_j B\,\varphi
+\int W_i A\,D_j B\,\partial_i\varphi \\
&\quad+\int D_i A\,W_j B\,\partial_j\varphi
+\int W_i A\,W_j B\,\partial_j\partial_i\varphi .
\end{aligned}
$$

Every integral here uses Lebesgue measure on $\mathbb R^V$. The proof applies Mathlib's line integration by parts with explicit integrability witnesses. No derivative in $T$ or $z$ is used. By the fundamental theorem of calculus,

$$
D_i A(v)=v_i\int_0^1 W_i A(v[i\leftarrow r v_i])\,dr.
$$

Thus both terms at the first leaf are bounded by $(1+\lVert v\rVert_\infty)X_e(v,T,z)$, where $X_e$ is the sum of the wavelet modulus and the integral of the rescaled wavelet modulus. Define $X_f$ in the same way. The sum of the four kernel moduli times $(1+\lVert v\rVert_\infty)^2$ is at most

$$
16 B \left(\frac{2}{1+\lVert v\rVert_\infty}\right)^{N+1}.
$$

Here $B$ controls seminorms with both indices at most $N+3$. [GreenDecay.lean](../Entangled/GreenDecay.lean) proves this estimate. The displayed majorant is integrable in $v$.

### Square estimate and limits

The transform $\widehat W(\xi)=-2\pi i\xi/(1+(2\pi\xi)^2)$ gives a squared ray integral at most one. For each fixed shift, Plancherel, transverse change of variables, and integration in scale yield

$$
\int_0^\infty\int_{\mathbb R^2} X_e(v,T,z)^2\,dz\,\frac{dT}{T}
\le 4|\Delta_e|^{-1}\lVert F_e\rVert_2^2 .
$$

The uniformity in $v$ permits the rescaling under the integral defining $X_e$. See [LeafEnergy.lean](../Entangled/LeafEnergy.lean). Apply Cauchy–Schwarz in $(T,z)$ and integrate the majorant in $v$. [ContinuousTwo.lean](../Entangled/ContinuousTwo.lean) obtains, for each oriented pair, the constant

$$
64B|\Delta_e\Delta_f|^{-1/2}
\int_{\mathbb R^V}\left(\frac{2}{1+\lVert v\rVert_\infty}\right)^{N+1}dv.
$$

[LeafReduction.lean](../Entangled/LeafReduction.lean) extends the bound on finite scale windows by Schwartz density and continuity of the truncated operator, then exhausts the positive scale axis. A finite maximum over selections supplies the uniform existential constant in the final proposition. This argument uses two independent leaf cancellations. It leaves the other continuous exponents and the general graph estimate unresolved.
