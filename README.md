# Entangled singular integral forms associated with undirected graphs

This repository gives a Lean proof of a continuous singular integral estimate for every finite simple graph with at least two edges and no isolated vertices. Each edge carries a function of its two endpoint variables. The variables shared by adjacent edges are what make the form *entangled*. The estimate holds throughout the open Hölder range, including for graphs with odd cycles.

The triangle gives a particularly useful consequence. The estimate implies uniform bounds for sharp truncations of the **triangular Hilbert transform** and convergence in the output norm throughout the open Banach range. The [main theorem](#main-theorem) is formalized in Lean. The [deduction for the triangle](#the-triangular-hilbert-transform) is a mathematical argument given below.

**Formalization author** · Vjekoslav Kovač

ChatGPT-6.3 Astra orchestrated by Vjekoslav Kovač discovered the proof formalized in Lean. OpenAI GPT-6 (Codex) wrote the Lean code and documentation and carried out the [AI reviews](docs/review.md).

[Main theorem](#main-theorem) · [Triangular Hilbert transform](#the-triangular-hilbert-transform) · [Proof guide](#how-the-graph-bound-is-proved) · [Lean verification](#lean-verification) · [Literature](#literature)

## Main theorem

**Continuous graph bound.** We use Lebesgue measure in each Euclidean variable and $dT/T$ in the scale variable. The edge inputs and the kernels may be complex-valued.

### The graph, linear forms and exponents

Let $G=(V,E)$ be a finite simple undirected graph with no isolated vertices and at least two edges. Write $N=|V|$. Choose an order $(i,j)$ for the endpoints of each edge $e=ij$. The order determines the arguments of $F_e$. Simplicity is tested on the unordered pairs.

For each vertex choose a real linear form $L_i\colon\mathbb R^2\to\mathbb R$. Write $Lz=(L_i z)_{i\in V}$. Require that the map $z\mapsto(L_i z,L_j z)$ be invertible for every edge. In coordinates, if $L_i z=\alpha_i z_1+\beta_i z_2$, this means

$$
\alpha_i\beta_j-\alpha_j\beta_i\ne 0 \qquad (ij\in E).
$$

Forms at nonadjacent vertices may coincide. Fix real exponents and edge inputs satisfying

$$
1<p_e<\infty,\qquad \sum_{e\in E}\frac{1}{p_e}=1,\qquad
F_e\in L^{p_e}(\mathbb R^2;\mathbb C).
$$

For $x=(x_i)_{i\in V}\in\mathbb R^V$ put

$$
\mathcal F(x)=\prod_{e=ij\in E}F_e(x_i,x_j).
$$

### Cancellation and the kernel family

Choose a set $P\subseteq V$ of vertices with

$$
P\not\subseteq\{i,j\}\qquad\text{for every }ij\in E.
$$

Equivalently, two vertices suffice if they are nonadjacent, and every set of three or more vertices works. The absence of isolated vertices rules out a singleton. On a triangle all three vertices must be selected.

For every $z\in\mathbb R^2$ and $T>0$, let $\varphi_{z,T}\in\mathcal S(\mathbb R^V;\mathbb C)$. Require the following three properties.

1. **Joint measurability.** The evaluation $(T,z,v)\mapsto\varphi_{z,T}(v)$ is measurable for the completion of the Lebesgue product on $(0,\infty)\times\mathbb R^2\times\mathbb R^V$.
2. **Uniform Schwartz bounds.** For every pair of nonnegative integers $k,n$, the quantity $S_{k,n}(\varphi_{z,T})$ defined below is bounded uniformly in $z,T$. These bounds may depend on $k,n$.
3. **Separate cancellation.** At every $z,T$, for every $i\in P$ and every fixed choice of the other coordinates, the integral in coordinate $i$ vanishes.

In the notation $v[i\leftarrow u]$ for replacing just $v_i$ by $u$, the last condition is

$$
\int_{\mathbb R}\varphi_{z,T}(v[i\leftarrow u])\,du=0
\qquad (i\in P,\ v\in\mathbb R^V).
$$

There is no product structure assumption on $\varphi_{z,T}$ and no smoothness requirement in $z$ or $T$. The seminorms used in Lean are

$$
S_{k,n}(\psi)=
\sup_{v\in\mathbb R^V}\|v\|_\infty^k\,
\|D^n\psi(v)\|_{\mathrm{op}}.
$$

Here $D^n$ is the iterated real Fréchet derivative, with the multilinear operator norm for the sup norm on $\mathbb R^V$ and the usual modulus on $\mathbb C$. At $n=0$ the derivative norm is $|\psi(v)|$, and the weight at $k=0$ is one.

### Estimate and uniformity

For fixed $G,L,p$ there exists a nonnegative integer $d$ such that for every $B\ge 0$ there is a finite $C\ge 0$ with the following property. For **every** permitted choice of $P$, kernel family and edge inputs as above, if

$$
\sup_{z\in\mathbb R^2,\ T>0} S_{k,n}(\varphi_{z,T})\le B
\qquad (0\le k\le d,\ 0\le n\le d),
$$

then

$$
\begin{aligned}
&\int_0^\infty\int_{\mathbb R^2}
\left|\int_{\mathbb R^V}
\mathcal F(x)\,T^{-N}
\varphi_{z,T}\!\left(\frac{x-Lz}{T}\right)\,dx\right|
\,dz\,\frac{dT}{T}\\
&\hspace{3em}\le C\prod_{e\in E}\|F_e\|_{L^{p_e}(\mathbb R^2)} .
\end{aligned}
$$

The same $C=C(G,L,p,B)$ works across all these choices. Higher seminorms must be uniformly finite for each family, but their values do not enter $C$. The two indices are bounded **separately** by $d$.

In Lean, `absIntegral` assigns $+\infty$ to a nonintegrable inner integrand. In fact, the local integrand is integrable for every $z$ and every $T>0$ under these hypotheses.

The placement of the absolute value matters. Cancellation takes place inside the integral in $x$. We sum the magnitudes of these local forms over **all** centres and positive scales. In particular one may insert an arbitrary measurable coefficient $a(z,T)$ of modulus at most one before integrating the local form in $z,T$. This observation allows restriction to any interval of scales in the argument below.

Two examples illustrate the geometry. For a bipartite graph take $L_i z=z_1$ on one part and $L_i z=z_2$ on the other. For an arbitrary graph, including a complete graph, choose distinct real numbers $\lambda_i$ and put $L_i z=z_1+\lambda_i z_2$. The edge determinants are then $\lambda_j-\lambda_i$. The constants may depend on the chosen forms.

## The triangular Hilbert transform

This section gives an **informal corollary** of the graph bound. It also specifies the sense in which the singular integral exists.

Let $1<p,q,r<\infty$ with $1/r=1/p+1/q$. For $0<\varepsilon<R<\infty$ set

$$
\mathcal T_{\varepsilon,R}(F,G)(x,y)
=\int_{\varepsilon<|v|<R}
 F(x-v,y)\,G(x,y-v)\,\frac{dv}{v}.
$$

Then for all $F\in L^p(\mathbb R^2)$ and $G\in L^q(\mathbb R^2)$,

$$
\sup_{0<\varepsilon<R<\infty}
\|\mathcal T_{\varepsilon,R}(F,G)\|_{L^r(\mathbb R^2)}
\le C_{p,q}\|F\|_{L^p(\mathbb R^2)}\|G\|_{L^q(\mathbb R^2)}.
$$

The truncations converge in $L^r$ as $\varepsilon\downarrow0$ and $R\uparrow\infty$ independently. Their limit defines the bounded triangular Hilbert transform with kernel $1/v$. The equivalent trilinear range is $1<p_{ab},p_{bc},p_{ac}<\infty$ with reciprocal sum one.

The supremum is **outside the norm**. This argument makes no assertion about the pointwise maximal truncation, almost-everywhere convergence, endpoints or $r<1$.

### 1. Put the three vertices on a plane

Take the triangle with ordered edges $ab,bc,ac$ and choose $P=\{a,b,c\}$. Use $a,b,c$ also for the three real vertex coordinates. Set

$$
Lz=(z_1,z_2,-z_1-z_2),\qquad
\mathcal F(a,b,c)=F_{ab}(a,b)F_{bc}(b,c)F_{ac}(a,c).
$$

Each edge determinant has absolute value one. The image plane is $a+b+c=0$, so the natural transverse variable is $v=a+b+c$. Put

$$
A(v)=\int_{\mathbb R^2}\mathcal F(a,b,v-a-b)\,da\,db,
\qquad M=\prod_{e\in E}\|F_e\|_{p_e}.
$$

For fixed $v$, the maps from $(a,b)$ to $(a,b)$, $(b,v-a-b)$ and $(a,v-a-b)$ all have Jacobian of absolute value one. Hölder's inequality on this slice gives

$$
|A(v)|\le \int_{\mathbb R^2}|\mathcal F(a,b,v-a-b)|\,da\,db\le M.
$$

In particular, replacing any one-dimensional kernel by another with difference $E\in L^1(\mathbb R)$ changes the pairing with $A$ by at most $M\|E\|_1$.

### 2. Integrate the Gaussian derivatives over the centres

Write $g_s$ for the centred Gaussian density of **variance** $s$ and $h_s$ for its normalized derivative,

$$
g_s(u)=(2\pi s)^{-1/2}\exp(-u^2/(2s)),
\qquad h_s(u)=\sqrt{s}\,g'_s(u).
$$

Use the fixed kernel $\varphi=h_1\otimes h_1\otimes h_1$. Each factor has integral zero. This Schwartz family satisfies all the hypotheses with a finite $B$ for the order $d$ chosen in the theorem. Let $C_\triangle$ be the resulting constant.

At $s=T^2$ we have $T^{-1}h_1(u/T)=h_s(u)$. Integrating the three translated factors in $z$ gives a convolution. Indeed, with $u=a-z_1$ and $w=b-z_2$, the third argument becomes $v-u-w$. Hence

$$
\begin{aligned}
&\int_{\mathbb R^2} h_s(a-z_1)h_s(b-z_2)h_s(c+z_1+z_2)\,dz\\
&\qquad=(h_s*h_s*h_s)(v)=s^{3/2}g'''_{3s}(v).
\end{aligned}
$$

The last identity follows by moving the three derivatives onto the convolution of the three Gaussians. The same integral with absolute values gives $(|h_s|*|h_s|*|h_s|)(v)$, of $L^1$ norm $\|h_1\|_1^3$. Thus on $0<\varepsilon<T<R<\infty$ the absolute integral with scale measure $dT/T$ is at most $M\|h_1\|_1^3\log(R/\varepsilon)$ by the slice estimate. This justifies Fubini.

Restrict the theorem to $\varepsilon<T<R$ and use the triangle inequality to move the modulus outside the centre and scale integrations. Since $ds/s=2\,dT/T$, we obtain

$$
\left|\int_{\mathbb R} A(v)K_{\varepsilon,R}(v)\,dv\right|
\le 2C_\triangle M,\qquad
K_{\varepsilon,R}(v)=
\int_{\varepsilon^2}^{R^2}s^{3/2}g'''_{3s}(v)\,\frac{ds}{s}.
$$

### 3. Recover sharp truncations with a uniform error

For $v\ne0$ and $\rho>0$ the substitution $u=v/\sqrt{s}$ gives

$$
\begin{aligned}
J_\rho(v)&=\int_{\rho^2}^{\infty}
s^{-1/2}g'''_3(v/\sqrt{s})\,\frac{ds}{s}\\
&=\frac{2}{v}\bigl(g''_3(v/\rho)-g''_3(0)\bigr).
\end{aligned}
$$

The first integrand uses $s^{3/2}g'''_{3s}(v)=s^{-1/2}g'''_3(v/\sqrt{s})$. Put $\kappa=-2g''_3(0)=2/(3\sqrt{6\pi})$. Then

$$
\frac{J_\rho(v)}{\kappa}
=\frac{\mathbf 1_{\{|v|>\rho\}}}{v}+\frac1\rho e(v/\rho),
\qquad
e(w)=\frac{1-(1-w^2/3)\exp(-w^2/6)-\mathbf 1_{\{|w|>1\}}}{w}.
$$

Set $e(0)=0$. Near zero the numerator is even, smooth and zero at the origin. Hence it is $O(w^2)$ and $e(w)=O(|w|)$. The constant term cancels at infinity, leaving rapid decay. Thus $e\in L^1(\mathbb R)$ and every rescaling $\rho^{-1}e(\cdot/\rho)$ has the same $L^1$ norm.

Subtract the two tails **before** pairing with $A$. The identity $K_{\varepsilon,R}=J_\varepsilon-J_R$ gives, up to values at the endpoints,

$$
\frac{K_{\varepsilon,R}(v)}{\kappa}
=\frac{\mathbf 1_{\{\varepsilon<|v|<R\}}}{v}
+\frac{e(v/\varepsilon)}{\varepsilon}-\frac{e(v/R)}{R}.
$$

Applying the slice bound to each error and reverting to the vertex coordinates yields

$$
\left|\int_{\varepsilon<|a+b+c|<R}
\frac{F_{ab}(a,b)F_{bc}(b,c)F_{ac}(a,c)}{a+b+c}
\,da\,db\,dc\right|
\le \left(\frac{2C_\triangle}{\kappa}+2\|e\|_1\right)M.
$$

### 4. Use duality and pass to the limit

Let $r'=r/(r-1)$ and choose $(p_{ab},p_{bc},p_{ac})=(r',p,q)$. The graph exponent condition is exactly $1/r'+1/p+1/q=1$. For a test function $H\in L^{r'}(\mathbb R^2)$ take

$$
F_{ab}(a,b)=\overline{H(a,b)},\quad
F_{bc}(b,c)=F(-b-c,b),\quad
F_{ac}(a,c)=G(a,-a-c).
$$

These changes preserve the three norms. With $(x,y,v)=(a,b,a+b+c)$ the last integral becomes the pairing of $\mathcal T_{\varepsilon,R}(F,G)$ with $H$. For fixed truncations, Minkowski and Hölder already give an $L^r$ bound with factor $2\log(R/\varepsilon)$. Duality now gives the asserted **uniform** bound. Conversely, every trilinear exponent triple in the open range has this form.

For smooth inputs supported in $[-D,D]^2$ the product in the truncation vanishes unless $|x|,|y|\le D$ and $|v|\le 2D$. On a symmetric interval near zero we may subtract $F(x,y)G(x,y)$ by oddness of $1/v$. The remaining numerator is uniformly $O(|v|)$. Thus the small-scale error tends to zero uniformly on a fixed square and the large-scale tail eventually vanishes. This proves joint $L^r$ convergence on smooth compactly supported inputs.

Finally, approximate $F,G$ by such $F_0,G_0$. Bilinearity bounds the change in every truncation by

$$
C_{p,q}\bigl(\|F-F_0\|_p\|G\|_q+\|F_0\|_p\|G-G_0\|_q\bigr).
$$

This tends to zero independently of both cutoffs. The Cauchy criterion in $L^r$ proves convergence for general inputs, with the same operator bound for the limit.

## How the graph bound is proved

The main difficulty is summing over scales. At one scale, the change of variables $x=Lz+Tv$ followed by Hölder in $z$ costs a product of determinant factors $\prod_{ij\in E}|\det(L_i,L_j)|^{-1/p_{ij}}$ and an integrable Schwartz envelope in $v$. The resulting bound is independent of $T$, so integrating that bound alone against $dT/T$ diverges at both ends. The proof uses the selected cancellations to control the sum over scales.

### The estimate on finite grids

Start with real step functions $U_e$ of modulus at most one. Divide each axis of $[-n,n)^2$, $n\ge1$ an integer, into $2^j$ equal half-open intervals for an integer $j\ge0$. Each $U_e$ is constant on every grid square and vanishes outside a prescribed nonempty union of squares of total area $s_e$. Write

$$
s_0=\min_e s_e,\qquad s_*=\max_e s_e,\qquad
H=\log(4s_*/s_0),\qquad \mathcal U(x)=\prod_{e=ij}U_e(x_i,x_j).
$$

With the Gaussians defined above, put

$$
H_t^P(v)=\prod_{i\in P}h_{t^2}(v_i)
            \prod_{i\notin P}g_{2t^2}(v_i).
$$

The key intermediate result, [`real_graph_windows`](Entangled/GraphConclusion.lean), holds for every $\beta>1$ and $0<a\le b<\infty$,

$$
\begin{aligned}
&2^{-N/2}\int_{(a,b]}\int_{\mathbb R^V}\int_{\mathbb R^2}
\left|\int_{\mathbb R^V}\mathcal U(x)H_t^P(x-Lz-y)\,dx\right|
\,dz\,\prod_{i\in V}g_{\beta t^2}(y_i)\,dy\,\frac{dt}{t}\\
&\hspace{3em}\le M_{G,L}(1+\beta)^4s_0 H^5 .
\end{aligned}
$$

The coefficient depends only on the graph and linear forms. The displayed integral averages over shifts with the Gaussian density. The bound is uniform in the window, mesh, box, support sets, entries and choice of $P$. The factor $2^{-N/2}$ normalizes **every** vertex factor by $1/\sqrt 2$. The centres, scales and shifts remain continuous. This estimate is proved inside the project.

### From vertex estimates to a graph estimate

1. **Choose a least-area edge.** Reweight the measures at its endpoints and adjust the kernel on that edge. The original local integral equals the new contraction times a positive normalizing factor. [WindowGraph](Entangled/WindowGraph.lean) moves that factor into the outer measure. The new kernel can be large, but both absolute marginals are bounded. The weights come from suprema of local averages. Their total variation and the excess over the reference masses have integrated bounds. See [ShiftReweight](Entangled/ShiftReweight.lean) and [ShiftBudget](Entangled/ShiftBudget.lean).
2. **Control cancellation at one vertex.** Gaussian cell masses turn the local problem into estimates for finite matrices. Differentiating scalar and trace-log functionals gives positive quadratic terms. Integration by parts in the centre, shift and scale variables converts these terms into two vertex estimates. When the endpoint weights move, the additional derivatives are controlled by the preceding variation bounds. The [moving-weight guide](blueprints/section43.md) and [vertex guide](blueprints/section62.md) follow these calculations.
3. **Use the graph dichotomy.** If the selected set contains a nonadjacent pair, no edge joins their two cancellation variables. Group the incident factors at each vertex and use the two vertex bounds with Cauchy–Schwarz. Otherwise the selected set is a clique with at least three vertices. Choose a triangle. Its shared edges couple the cancellation variables. Split their matrices into singular-value bands, estimate the low modes by regularized quadratic forms and sum the remaining projections using the vertex bounds. The [graph guide](blueprints/section3.md) treats the positions of the least-area edge and accounts for the fifth power of the logarithm.

### General kernels and unrestricted inputs

Coordinate cancellation forces $\widehat\varphi$ to vanish on $\xi_i=0$ for every $i\in P$. One can divide by the corresponding frequency factors with bounds on a finite set of Schwartz seminorms. A dyadic frequency partition then expands the kernel into shifted Gaussian products at scales $2^{-j}T$. The coefficients admit a summable envelope, uniform in the parameters. A mixture over $\beta>1$ with sufficiently fast decay absorbs the factor $(1+\beta)^4$. See [MixedDivision](Entangled/MixedDivision.lean), [FrequencyLimit](Entangled/FrequencyLimit.lean) and [GeneralKernels](Entangled/GeneralKernels.lean).

Expanding the real and imaginary parts handles complex tables. Interpolation of the restricted estimate with its logarithmic loss gives the strong estimate at every interior exponent tuple. The constants survive refinement of the mesh, exhaustion of the plane and exhaustion of the positive scale axis. [ContinuousGrid](Entangled/ContinuousGrid.lean) performs these limiting steps.

Finally, [GraphCompletion](Entangled/GraphCompletion.lean) obtains a jointly measurable version by agreement on a countable dense set of spatial arguments and continuity in the spatial variable. It retains the whole kernel on a full-measure set of parameter pairs and uses zero elsewhere. This preserves all the required seminorm bounds and cancellation identities. The [proof guide](blueprints/proof.md) gives the intermediate statements and module references.

## Lean verification

The sole comparison target is `Entangled.continuous_graph_bound`. Its signature in [Solution.lean](Solution.lean) is

```lean
theorem continuous_graph_bound (G : Graph V E) (L : Forms V) (p : E → ℝ) :
    TheoremTwoAE G L p
```

[Challenge.lean](Challenge.lean) gives an independently reviewed specification importing only Mathlib. The following table maps the mathematical statement to the definitions printed in the [statement report](reports/statement.log).

| Mathematical data | Lean declarations |
| --- | --- |
| Finite graph, ordering, transversality | `Graph`, `edge`, `Forms`, `edgeMap`, `Transverse` |
| Open exponent range and input spaces | `Holder`, `Inputs`, `normProduct` |
| Selection, measurability and cancellations | `Selected`, `Family`, `AdmissibleAE` |
| Uniformity in the finite set of seminorms | `Controlled`, `TheoremTwoAE` |
| Local integrand and absolute value | `graphProduct`, `center`, `localForm`, `absIntegral` |
| Integration in the centres and scales | `scaleCost`, `continuousCost` |

The `AE` in `TheoremTwoAE` concerns joint measurability. [Parameters](Entangled/Parameters.lean) proves integrability of the local integrand at **every** centre and positive scale. The completed-measure argument proves measurability of the centre integrand for almost every scale and of the scale integrand for the outer integral.

### Reproduce the checks

The project pins [Lean 4.35.0](lean-toolchain) and [Mathlib at `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With the pinned toolchain active, Python 3 and a Linux environment supporting Bubblewrap, run from the project root

```bash
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
python3 scripts/check-revisions.py
lake build Entangled Challenge Solution
lake env lean scripts/statement.lean
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
bash scripts/verify-comparator.sh comparator.json
```

The one `sorry` in Challenge marks the problem for Comparator. The proof and its dependencies never import Challenge. The solution uses no admissions, custom axioms or native-execution assumptions. The [axiom report](reports/axioms.log) and [audit](reports/audit.log) cover 2,023 named declarations. The union of their dependencies, also the exact list for the main theorem, is `propext`, `Classical.choice` and `Quot.sound`.

The [local Comparator run](reports/comparator.log) matched the specification and replayed the solution with Lean, NanoDa and con-ron. The [sandbox attempt](reports/sandbox-attempt.log) failed during Bubblewrap setup, so the successful local comparison ran on the inspected checkout with process isolation disabled. The [Lean build workflow](.github/workflows/lean.yml) uses sandboxed comparison on pushes, pull requests and manual runs. The [verification record](docs/verification.md) distinguishes local results from hosted checks.

See [formalization.yaml](formalization.yaml) for structured metadata, [NOTICE](NOTICE) for code reuse and attribution, and [LICENSE](LICENSE) for the Apache 2.0 licence.

## Literature

The references are grouped by their relation to the theorem. They provide mathematical context and related results. The Lean proof imports Mathlib and the modules of this repository. It assumes none of the analytic estimates listed below.

### The triangular Hilbert transform and the simplex problem

For the problem formulation see Thiele’s Problem 13 in the first reference and the singular Brascamp–Lieb survey below. The full open scalar range is also treated by Li, Liu, Wang and Wu. Their distinction between uniform scalar bounds and maximal estimates is relevant here. The corollary above gives the uniform bound. A pointwise maximal inequality puts the supremum inside the output norm.

- L. Grafakos, D. Oliveira e Silva, M. Pramanik, A. Seeger and B. Stovall, [Some problems in harmonic analysis](https://arxiv.org/abs/1701.06637), 2017. See [§9, Problem 13](https://arxiv.org/pdf/1701.06637#page=13).
- V. Kovač, C. Thiele and P. Zorin-Kranich, [Dyadic triangular Hilbert transform of two general functions and one not too general function](https://arxiv.org/abs/1506.00861), *Forum Math. Sigma* **3** (2015), e25.
- T. Tao, [Cancellation for the multilinear Hilbert transform](https://arxiv.org/abs/1505.06479), *Collect. Math.* **67** (2016), 191–206.
- P. Zorin-Kranich, [Cancellation for the simplex Hilbert transform](https://arxiv.org/abs/1507.02436), *Math. Res. Lett.* **24** (2017), 581–592.
- P. Durcik, V. Kovač and C. Thiele, [Power-type cancellation for the simplex Hilbert transform](https://arxiv.org/abs/1608.00156), *J. Anal. Math.* **139** (2019), 67–82.
- P. Durcik and J. Roos, [Averages of simplex Hilbert transforms](https://arxiv.org/abs/1812.11701), *Proc. Amer. Math. Soc.* **149** (2021), 633–647.
- F. Y.-H. Lin and L. Slavíková, [Rough averages of triangular Hilbert transforms](https://arxiv.org/abs/2607.20206), preprint, 2026.
- OpenAI, [The maximal triangular Hilbert transform at the symmetric point](https://github.com/openai/math/tree/main/preprints/The-maximal-triangular-Hilbert-transform-at-the-symmetric-point-September-24-2026), 24 September 2026.
- OpenAI, [An $L^3$ bound for the dyadic triangular Hilbert form](https://github.com/openai/math/tree/main/preprints/An-L3-bound-for-the-dyadic-triangular-Hilbert-form-October-5-2026), 5 October 2026.
- OpenAI, [Annular variation of the triangular Hilbert transform at the symmetric point](https://github.com/openai/math/tree/main/preprints/Annular-variation-of-the-triangular-Hilbert-transform-at-the-symmetric-point-October-5-2026), 5 October 2026.
- W. Li, B. Liu, H. Wang and S. Wu, [The triangular Hilbert transform: the full Hölder range and maximal truncations](https://arxiv.org/abs/2612.22040), preprint, 14 December 2026. Theorem B treats the full open scalar range. Theorem A treats maximal truncations for both input exponents strictly above two.

### Entangled forms, graphs and hypergraphs

The graph formulation connects the triangle with bipartite paraproducts and more general patterns of shared variables. The first two references develop the dyadic graph setting. The quadrilinear results give continuous examples with four coupled inputs.

- V. Kovač, [Bellman function technique for multilinear estimates and an application to generalized paraproducts](https://arxiv.org/abs/1108.0917), *Indiana Univ. Math. J.* **60** (2011), 813–846. See §6.2 for the triangle.
- V. Kovač and C. Thiele, [A $T(1)$ theorem for entangled multilinear dyadic Calderón–Zygmund operators](https://arxiv.org/abs/1305.4752), *Illinois J. Math.* **57** (2013), 775–799.
- V. Kovač, [Multilinear singular integrals with entangled structure](https://web.math.pmf.unizg.hr/~vjekovac/files/OWR_2014_Multilinear_entangled.pdf), in [Real Analysis, Harmonic Analysis and Applications](https://doi.org/10.4171/OWR/2014/34), *Oberwolfach Rep.* **11** (2014), no. 3, 1885–1888.
- P. Durcik, [An $L^4$ estimate for a singular entangled quadrilinear form](https://arxiv.org/abs/1412.2384), *Math. Res. Lett.* **22** (2015), 1317–1332.
- P. Durcik, [$L^p$ estimates for a singular entangled quadrilinear form](https://arxiv.org/abs/1506.08150), *Trans. Amer. Math. Soc.* **369** (2017), 6935–6951.
- M. Stipčić, [$T(1)$ theorem for dyadic singular integral forms associated with hypergraphs](https://arxiv.org/abs/1902.10462), *J. Math. Anal. Appl.* **481** (2020), 123496.
- V. Kovač, [Density theorems for anisotropic point configurations](https://arxiv.org/abs/2008.01060), *Canad. J. Math.* **74** (2022), 1244–1276.

### Brascamp–Lieb inequalities and singular variants

- H. J. Brascamp and E. H. Lieb, [Best constants in Young’s inequality, its converse, and its generalization to more than three functions](<https://doi.org/10.1016/0001-8708(76)90184-5>), *Adv. Math.* **20** (1976), 151–173.
- E. H. Lieb, [Gaussian kernels have only Gaussian maximizers](https://doi.org/10.1007/BF01233426), *Invent. Math.* **102** (1990), 179–208.
- J. Bennett, A. Carbery, M. Christ and T. Tao, [The Brascamp–Lieb inequalities: finiteness, structure and extremals](https://arxiv.org/abs/math/0505065), *Geom. Funct. Anal.* **17** (2008), 1343–1415.
- P. Durcik and C. Thiele, [Singular Brascamp–Lieb inequalities with cubical structure](https://arxiv.org/abs/1809.08688), *Bull. Lond. Math. Soc.* **52** (2020), 283–298.
- P. Durcik and C. Thiele, [Singular Brascamp–Lieb: a survey](https://arxiv.org/abs/1904.08844), in *Geometric Aspects of Harmonic Analysis*, Springer INdAM Ser. **45** (2021), 321–349.
- P. Durcik, L. Slavíková and C. Thiele, [Local bounds for singular Brascamp–Lieb forms with cubical structure](https://arxiv.org/abs/2112.15101), [*Math. Z.* **302** (2022), 2375–2405](https://doi.org/10.1007/s00209-022-03148-8).
- C. Muscalu and Y. Zhai, [Five-linear singular integral estimates of Brascamp–Lieb type](https://arxiv.org/abs/2001.09064), *Anal. PDE* **15** (2022), 1011–1095.
- F. Y.-H. Lin, [On the family of singular Brascamp–Lieb inequalities with dimension datum $(1,2,2,1)$](https://arxiv.org/abs/2212.11066), *Mathematika* **71** (2025), e70003.
- L. Becker, P. Durcik and F. Y.-H. Lin, [On trilinear singular Brascamp–Lieb integrals](https://arxiv.org/abs/2411.00141), *J. Lond. Math. Soc.* (2) **114** (2026), e70729.

### Bilinear Hilbert transforms, twisted paraproducts and multipliers

- R. R. Coifman and Y. Meyer, [On commutators of singular integrals and bilinear singular integrals](https://doi.org/10.1090/S0002-9947-1975-0380244-8), *Trans. Amer. Math. Soc.* **212** (1975), 315–331.
- M. Lacey and C. Thiele, [$L^p$ estimates on the bilinear Hilbert transform for $2<p<\infty$](https://doi.org/10.2307/2952458), *Ann. of Math.* (2) **146** (1997), 693–724.
- M. Lacey and C. Thiele, [On Calderón’s conjecture](https://doi.org/10.2307/120971), *Ann. of Math.* (2) **149** (1999), 475–496.
- C. Muscalu, T. Tao and C. Thiele, [Multi-linear operators given by singular multipliers](https://arxiv.org/abs/math/9910039), *J. Amer. Math. Soc.* **15** (2002), 469–496.
- C. Demeter and C. Thiele, [On the two-dimensional bilinear Hilbert transform](https://arxiv.org/abs/0803.1268), *Amer. J. Math.* **132** (2010), 201–256.
- F. Bernicot, [Fiber-wise Calderón–Zygmund decomposition and application to a bi-dimensional paraproduct](https://arxiv.org/abs/1011.3614), *Illinois J. Math.* **56** (2012), 415–422.
- V. Kovač, [Boundedness of the twisted paraproduct](https://arxiv.org/abs/1011.6140), *Rev. Mat. Iberoam.* **28** (2012), 1143–1164.
- F. Bernicot and V. Kovač, [Sobolev norm estimates for a class of bilinear multipliers](https://arxiv.org/abs/1307.7910), *Commun. Pure Appl. Anal.* **13** (2014), 1305–1315.
- V. Kovač and K. A. Škreb, [One modification of the martingale transform and its applications to paraproducts and stochastic integrals](https://arxiv.org/abs/1307.6403), *J. Math. Anal. Appl.* **426** (2015), 1143–1163.
- F. Bernicot and P. Durcik, [Boundedness of some multi-parameter fiber-wise multiplier operators](https://arxiv.org/abs/2007.02211), *Indiana Univ. Math. J.* **71** (2022), 2063–2098.

### Curved variants, variation and ergodic averages

- P. Durcik, V. Kovač, K. A. Škreb and C. Thiele, [Norm variation of ergodic averages with respect to two commuting transformations](https://arxiv.org/abs/1603.00631), *Ergodic Theory Dynam. Systems* **39** (2019), 658–688.
- M. Christ, P. Durcik and J. Roos, [Trilinear smoothing inequalities and a variant of the triangular Hilbert transform](https://arxiv.org/abs/2008.10140), *Adv. Math.* **390** (2021), 107863.
- M. Christ, P. Durcik, V. Kovač and J. Roos, [Pointwise convergence of certain continuous-time double ergodic averages](https://arxiv.org/abs/2011.06370), *Ergodic Theory Dynam. Systems* **42** (2022), 2270–2280.
- M. Hsu, F. Y.-H. Lin and A. Stokolosa, [A study guide for “Trilinear smoothing inequalities and a variant of the triangular Hilbert transform”](https://arxiv.org/abs/2311.11391), 2023, revised 2024.
- J. Li, X. Wang and H. Yu, [The boundedness of the triangular Hilbert transforms along curves](https://doi.org/10.1016/j.jmaa.2025.129343), *J. Math. Anal. Appl.* **547** (2025), 129343.

### Related formalizations and exposition

- OpenAI, [Scope of the Lean proof of the symmetric maximal estimate](https://github.com/openai/math/blob/main/lean/docs/082.md), 2026. This concerns the maximal operator from $L^3\times L^3$ to $L^{3/2}$.
- J. Roos, [Formalization of bounds for the triangular Hilbert transform](https://github.com/roos-j/lean-triangular), Lean project, 2026.
- P. Zorin-Kranich, [Off-diagonal bounds (dyadic case)](https://github.com/roos-j/lean-triangular/pull/1), pull request 1 in `lean-triangular`, 2 December 2026.
- P. Durcik and J. Roos, [Boundedness of higher-dimensional twisted paraproducts](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000019&version=1), PALOMAR-2026-11-26-000019, version 1 (2026). [Lean formalization](https://github.com/roos-j/lean-twisted).
- L. Becker, [On the triangular Hilbert transform](https://researchseminars.org/talk/UCLAAnalysisSeminar/269/), UCLA Analysis and PDE Seminar, 23 October 2026.
- AI Proved What?, [Triangle, tamed? The triangular Hilbert transform at the symmetric point](https://aiprovedwhat.com/episodes/082-triangular-hilbert-transform-symmetric-point/), episode 082, video and transcript, October 2026.
