# Proof guide to the two graph estimates

This is an AI reconstruction of the argument in Vjekoslav Kovač, *Entangled singular integral forms associated with undirected graphs*, 16 December 2026. The paper attributes the source proofs to ChatGPT-6.3 Astra. This guide describes the mathematical obligations, including those still open in Lean. Only the declarations and verification reports establish what the repository proves.

The references below use the source's section, equation and TeX label numbers. The source file has SHA-256 digest `a650391101b3a861d60a1b2f37695ec54c01dae95a7aae7e18970a1869b1438f`.

## How the proofs fit together

| Source | Input | Output |
| --- | --- | --- |
| §1, lines 53–219 | Graph, exponents, laws or kernels | The two targets |
| §2, lines 347–454 | Restricted bounds uniform in truncation | Strong estimates including limits |
| §2, lines 456–576 | Local weights and new measures | Two vertex estimates sufficient for each model |
| §3, lines 578–844 | Both vertex estimates | Restricted bound for any graph |
| §4, lines 846–1152 | Bounded and Schur kernels on finite partitions | Positive row variations and controlled column losses |
| §4, lines 1154–1316 | Weight inequalities and a budget at each scale | Size and first variation bounds |
| §5, lines 1318–1450 | Child laws, §4 | Both vertex estimates, hence Theorem 1 |
| §6, lines 1452–1713 | Transverse centers, Gaussian shifts, §4 | Both vertex estimates, hence Proposition 3 |
| §6, lines 1715–1782 | Proposition 3, coordinate cancellation | Theorem 2 |

The continuous proof uses the shared graph and matrix estimates and proves its own summation inequality. The examples in §§1.3–1.4 and sharpness arguments in §7 are consequences or tests of the scope. They are unnecessary for proving the two targets.

## 1. Statements and quantifiers

Let $G=(V,E)$ be finite, simple and undirected. Require $|E|\ge2$ and an incident edge at every vertex. Choose an order of the two ends of each edge once. Each unordered pair occurs at most once. Write $N=|V|$, $x_e=(x_i,x_j)$ in the chosen order, and $\mathcal F(x)=\prod_{e\in E}F_e(x_e)$. All coordinate measures below are Lebesgue unless specified otherwise. The $F_e$ may be complex and measurable, with finite indicated norms.

* (1.1) `eq:selection` requires $P\subseteq V$ and $\forall e\in E,\ \exists i\in P,\ i\notin e$. This is a separate witness for each edge.
* (1.2) `eq:holder` requires finite real exponents $1<p_e<\infty$ and $\sum_e1/p_e=1$. Put $\theta_e=1/p_e$.

### Theorem 1, `th:dyadic`

Fix an integer $q\ge2$. The generation $k$ boxes are all products of half-open $q$-adic intervals $[j_i/q^k,(j_i+1)/q^k)$ inside $[0,1)$, with $0\le j_i<q^k$. Each box $Q$ has a probability law $\rho_Q$ on full digit vectors $d\in\{0,\ldots,q-1\}^V$. Its child $Qd$ replaces each $j_i$ by $qj_i+d_i$. Set $\pi([0,1)^V)=1$ and $\pi(Qd)=\pi(Q)\rho_Q(d)$.

For every ordered edge $ij$ and every digit pair $l,k'$, (1.3) `eq:law` requires

$$
\sum_{d\,:\,d_i=l,\ d_j=k'}\rho_Q(d)=q^{-2}.
$$

There is no joint independence requirement. Laws can vary with the entire prefix. At $i\in P$ take arbitrary $\sigma_{i,Q}$ constant on each of the $q$ child intervals of $I_i(Q)$, of modulus at most one and of uniform mean zero there on the parent. At $i\notin P$ take $\sigma_{i,Q}=1$. Let $\nu_{i,Q}$ be normalized Lebesgue measure on $I_i(Q)$. With these conventions (1.4) `eq:dyad` asks for a finite constant $C_{G,q,\vec p}$ such that

$$
\sum_{k\ge0}\sum_{Q\in\mathcal Q_k}\pi(Q)
\left|\int_Q\mathcal F(x)\prod_{i\in V}\sigma_{i,Q}(x_i)
\,d\Big(\bigotimes_i\nu_{i,Q}\Big)(x)\right|
\le C_{G,q,\vec p}\prod_e\|F_e\|_{L^{p_e}([0,1)^2)} .
$$

This includes the root. The inner expectation always uses independent coordinates. The law controls only the outer weights. An equivalent formulation bounds every partial sum by the same quantity and takes its supremum.

### Theorem 2, `th:continuous`

Choose real linear forms $L_i$ on $\mathbb R^2$. Condition (1.5) `eq:transverse` requires $\det(L_i,L_j)\ne0$ on each edge. Repeated forms are allowed at nonadjacent vertices. Put $Lz=(L_i z)_{i\in V}$. Take a measurable family $\varphi_{z,T}\in\mathcal S(\mathbb R^V)$, $z\in\mathbb R^2$, $T>0$, with all Schwartz seminorms bounded uniformly. Condition (1.6) `eq:mean` requires for each selected $i$, with every other coordinate fixed,

$$
\int_{\mathbb R}\varphi_{z,T}(v)\,dv_i=0.
$$

There is no product assumption or regularity requirement in $z,T$ beyond measurability. The target (1.7) `eq:cts` is

$$
\int_0^\infty\!\int_{\mathbb R^2}
\left|\int_{\mathbb R^V}\mathcal F(x)T^{-N}
 \varphi_{z,T}((x-Lz)/T)\,dx\right|\,dz\,\frac{dT}{T}
\le C\prod_e\|F_e\|_{L^{p_e}(\mathbb R^2)}.
$$

The constant may depend on $G,\vec p,L$ and finitely many uniform Schwartz seminorms. One way to make this uniformity explicit is to choose a finite order $D$ and a constant $C_0$ before the family, and use

$$
C=C_0\sup_{z,T,v,\ |\alpha|\le D}
 (1+\|v\|)^D|\partial^\alpha\varphi_{z,T}(v)|.
$$

The order can be increased to cover any finite collection used below. The dependence is linear by rescaling the family and treating the zero family separately. A common order and constant can cover all admissible $P$ because $V$ is finite.

**Finiteness matters.** A nonnegative infinite sum or integral must be finite as part of the conclusion. Real-valued totalizations that return zero on divergence cannot capture that assertion alone. Each local integral is absolutely convergent by Hölder on the product of interval probabilities, or on a measure with product density $\prod_i(1+|x_i|)^{-2}$ times a constant depending on $z,T$. Each edge marginal of the latter has bounded density. For complex data the absolute values can equivalently be implemented by phases of modulus at most one at each box or center and scale. The phase at a zero can be set to zero.

## 2. Common reductions

### Gaussian model, Proposition 3, `prop:gauss`

For variance $s>0$ define $g_s(v)=(2\pi s)^{-1/2}\exp(-v^2/(2s))$ and $h_s=\sqrt{s}\,g_s'$. A Gaussian of variance zero denotes a point mass at zero. For $t>0,\ \beta\ge0$ use

$$
p_i=L_i z+y_i,\qquad
d\omega_t=dz\prod_i g_{\beta t^2}(y_i)\,dy_i,\qquad
d\nu_i=g_{2t^2}(x_i-p_i)\,dx_i.
$$

Here $p_i$ is a scalar center, distinct from an edge exponent $p_e$. On $P$ use $D_i=h_{t^2}(x_i-p_i)/g_{2t^2}(x_i-p_i)$, a uniformly bounded ratio by Gaussian decay. Elsewhere use $D_i=1$. Under (1.1), (1.2), (1.5) the intermediate target is

$$
\int_0^\infty\!\int_{\mathbb R^2\times\mathbb R^V}
\left|\int_{\mathbb R^V}\mathcal F(x)\prod_iD_i(x_i)\,d\nu_i(x_i)\right|
\,d\omega_t\,\frac{dt}{t}
\le C(1+\beta)^C\prod_e\|F_e\|_{p_e}.
$$

The notation $\prod_iD_i(x_i)\,d\nu_i(x_i)$ means the product of the multipliers against the product measure. The discrete model takes $D_i=\sigma_{i,Q}$, $\nu_i=\nu_{i,Q}$ and uses $\beta=0$ in bounds. Expand inputs and discrete selected multipliers into real and imaginary parts before using real matrix formulas. The resulting finite factor depends only on the graph.

### Finite reductions and interpolation

Initially restrict to generations $0,\ldots,n$ with leaves at $n+1$, or $t\in[t_0,t_1]$ with $0<t_0<t_1<\infty$. Use bounded, compactly supported step inputs on finite rectangular grids and a common partition per vertex. In the discrete model include every cut through generation $n+1$. The local spaces $\mathcal X_i$ are $I_i(Q)$ or $\mathbb R$. Product domains $\mathcal X_J$ use one copy per vertex, with a one-point probability space for an empty tuple.

At generation $k$, every fixed pair of edge intervals has total weight $q^{-2k}$ by induction using (1.3). The two normalized interval densities supply the inverse factor. In the Gaussian model at fixed $y$ the change $z\mapsto(p_i,p_j)$ gives $|\det(L_i,L_j)|^{-1}$ and each Gaussian integrates to one. Hence the joint measure on parameters and coordinates projects to Lebesgue measure on an edge times that fixed constant (one in the discrete case). Hölder at one scale, using bounded multipliers, controls approximation on each finite truncation.

For $|F_e|\le\mathbf 1_{E_e}$ let $0<n_e=|E_e|<\infty$, $n_0=\min_e n_e$, $n_*=\max_e n_e$, $\tau=n_0/(2n_*)$ and $H=\log(2/\tau)$. Null inputs contribute zero. The restricted target (2.1) `eq:goal` is

$$
C(1+\beta)^C n_0 H^C .
$$

Throughout, constants and fixed powers denoted by $C$ may change, depending on $G,\vec p$ and $q$ or $L$. They must be uniform in truncation, partition, sets, laws, eligible signs and $\beta$ except for the displayed factors.

To recover strong bounds take $0<\epsilon<\min_e\theta_e$. The largest support contributes a gain $(n_*/n_0)^{\min_e\theta_e}$ over $n_0$ in $\prod n_e^{\theta_e}$. Absorb $H^C$ keeping a factor $(n_0/n_*)^\epsilon$. Restrict each input to $2^l\le |F_e|<2^{l+1}$ of measure $n_{e,l}>0$, normalize by $2^{l+1}$, and group terms into

$$
A_e(k)=\sum_{l\,:\,2^k\le n_{e,l}<2^{k+1}}
              2^l n_{e,l}^{\theta_e},\qquad k\in\mathbb Z.
$$

Geometric summation in $l$ within a bin gives $\sum_k A_e(k)^{p_e}\lesssim\sum_l2^{lp_e}n_{e,l}\le\|F_e\|_{p_e}^{p_e}$. Multilinearity followed by the triangle inequality leaves the sum of $\prod_e A_e(k_e)$ weighted by $2^{-\epsilon(\max k_e-\min k_e)}$ up to a fixed factor. Fix one index as origin. For each vector of differences apply Hölder in the common translation. The number of difference vectors of spread at most $d$ is at most $(2d+1)^{|E|-1}$, so the exponential is summable. Pass to general inputs on each truncation by density and the one-scale bound on multilinear differences. Exhaust all generations or all positive scales by monotone convergence.

### The distinguished edge and the vertex estimates

Choose $ab$ with $n_{ab}=n_0$, put $U=F_{ab}$ and $u=|U|$. At each choice of parameters find $m\ge\tau$, $w_i(x_i)\ge\tau/2$ for $i=a,b$, all bounded by fixed constants, with $\int_{\mathcal X_b}u\,d\nu_b\lesssim w_a$, $\int_{\mathcal X_a}w_a\,d\nu_a\lesssim m$ and their interchanges. The constructions in §§5–6 also ensure constancy of $w_i$ on cells of $x_i$.

Set, as in (2.2) `eq:weights`,

$$
d\mu_i=\gamma_i\,d\nu_i,\quad
\gamma_a=w_a/m,\quad\gamma_b=w_b/m,\quad
\gamma_i=1\ (i\ne a,b),\quad S=mU/(w_aw_b).
$$

All masses are bounded. Choose a sufficiently large fixed $C_0$ and $K=C_0\tau^{-2}\ge2$. Then (2.3) `eq:schur` gives $|S|\le K$ and both absolute partial integrals of $S$ against the respective $\mu_i$ are bounded by constants. For instance $\int |S|\,d\mu_b=w_a^{-1}\int u\,d\nu_b$. Consequently $\|S\|_{\mathrm{op}}\lesssim1$ by Schur's test and $\log(4K)\lesssim H$.

Write $\mathfrak S f$ for $\sum_{k=0}^n\sum_{Q\in\mathcal Q_k}\pi(Q)m_Qf(Q)$ or $\int_{t_0}^{t_1}\int_{\mathbb R^2\times\mathbb R^V}mf\,d\omega_t\,dt/t$. With $M_{ab}=S$ and $M_e=F_e$ otherwise, (2.4) `eq:form` is

$$
\mathfrak S\left|\int_{\mathcal X_V}\prod_e M_e(x_e)
                        \prod_i D_i(x_i)\,d\mu_i(x_i)\right|.
$$

It is exactly the restricted expression because $mS\,d\mu_a\,d\mu_b=U\,d\nu_a\,d\nu_b$.

A kernel acts by integration from its column $L^2$ space to its row $L^2$ space. In orthonormal normalized cell indicators, matrix entries are kernel values times the square roots of the two cell masses multiplied together. Zero masses can be discarded. Replace an intervening multiplier by its weighted average on each positive cell. Hilbert–Schmidt norms are the corresponding kernel $L^2$ norms.

For $X\ge0$, self-adjoint $V$ and $0<\delta\le1/2$, define

$$
\Phi_\delta(X)=\operatorname{tr}((X+\delta I)\log(I+X/\delta)-X),
\quad
b_X^\delta(V)=\int_\delta^\infty
\|(\lambda I+X)^{-1/2}V(\lambda I+X)^{-1/2}\|_{\mathrm{HS}}^2\,d\lambda.
$$

The gradient of the trace functional is $\log(I+X/\delta)$. Differentiating its integral formula with integrand $\lambda^{-1}I-(\lambda I+X)^{-1}$ gives Hessian $b_X^\delta$. For $0\le X'\le cX$, $c\ge1$, the operator $(\lambda I+X)^{-1/2}(\lambda I+X')^{1/2}$ has norm at most $\sqrt c$. Inserting it on both sides gives (2.5) `eq:order`, $b_X^\delta(V)\le c^2 b_{X'}^\delta(V)$.

Fix a selected vertex $r$ and a nonempty subset of its incident edges with neighbor set $I$. This star and any grouping used below are fixed across parameters.

1. For (2.6) `eq:test1` use bounded kernels, substituting $S/K$ for $S$. Partition the star into one or two nonempty groups. Within each group multiply the kernels keeping separate columns, then concatenate the groups on a direct sum of column spaces to obtain $J$. For every $0<\delta\le1/2$ require

$$
\mathfrak S\mathcal H_\delta(J,D_r)
\lesssim(1+\beta)^C n_0(H+\log(2/\delta))^C,
\quad
\mathcal H_\delta(J,D)=b_{J^*J}^\delta(J^*DJ).
$$

2. Use the original $M_e$, including $S$. For $w\ge0$ depending on $W\subseteq V\setminus\{r\}$ define

$$
H_r(w)=\int_{\mathcal X_{I\cup W}} w
\left|\int_{\mathcal X_r}D_r\prod_{i\in I} M_{ri}\,d\mu_r\right|^2
\,d\mu_{I\cup W}.
$$

Here $d\mu_J$ denotes product measure and each incident kernel is transposed as needed to put $r$ in the row. For $W=\varnothing$, $H_r=H_r(1)$. Estimate (2.7) `eq:test2` requires $\mathfrak S H_r\lesssim(1+\beta)^C n_0 H^C$. A special weighted consequence follows in §3.

## 3. From vertices to graphs

From here $a,b,c$ may be relabeled. The distinguished edge is always the one carrying $S$. Local integrals use the changed measures. The notation $dh$ means the product of those measures over an outside tuple $h$.

### Factoring a block of the Gram matrix

In an eigenbasis of $G=FF^*$ with bounded eigenvalues $s_i\ge0$, integrate the $ij$ entry of the Hessian over $\lambda\ge\delta+s_i+s_j$. The denominator $(\lambda+s_i)(\lambda+s_j)$ is at most $4\lambda^2$ there. Thus (3.1) `eq:lower` gives

$$
b_G^\delta(V)\ge\frac14\sum_{i,j}
 \frac{|V_{ij}|^2}{\delta+s_i+s_j}\gtrsim\|V\|_{\mathrm{HS}}^2 .
$$

Set $W_{ij}=V_{ij}/(\delta+s_i+s_j)$. Then $W=W^*$, $V=GW+WG+\delta W$ and $\|WF\|_{\mathrm{HS}}^2+\delta\|W\|_{\mathrm{HS}}^2\lesssim b_G^\delta(V)$. For $J=[X\ Y]$ take $F=J^*$ and $V=J^*DJ$. Write $R,T$ for the column blocks of $JW$ and $E$ for $\sqrt\delta$ times the off-diagonal block of $W$. This gives (3.2) `eq:split`,

$$
X^*DY=X^*T+R^*Y+\sqrt\delta\,E,\qquad
\|T\|_{\mathrm{HS}}^2+\|R\|_{\mathrm{HS}}^2+\|E\|_{\mathrm{HS}}^2
\lesssim\mathcal H_\delta(J,D).
$$

Take $X(x,a,h_1)=A(x,a)U_1(x,h_1)$, $Y(x,c,h_2)=B(x,c)U_2(x,h_2)$ with $|U_i|\le1$. Assume $0\le w(h_1,h_2)\le K$ with each partial integral bounded uniformly in the remaining group. In right singular bases of $A,B$ with singular values $\alpha_i,\beta_j$ including zeros, put $P_h=A^*D U_1(\cdot,h_1)U_2(\cdot,h_2)B$. Then (3.3) `eq:wd` states

$$
\int_{\mathcal X_h}w(h)\sum_{i,j}
\frac{|(P_h)_{ij}|^2}{K\delta+\alpha_i^2+\beta_j^2}\,dh
 \lesssim\mathcal H_\delta(J,D).
$$

For the first term of (3.2) take out $\alpha_i$ and use Bessel in the left singular vectors, omitting zero rows. The resulting bound is $\|T_{h_2}\|_{\mathrm{HS}}^2$. Integrate first in $h_1$. Reverse roles for the second term and use $w\delta/(K\delta)\le1$ for the error. If some outside variables are unused, append integration maps $P_1,P_2$ on the right of the original blocks and use $TP_2,RP_1,P_1^*EP_2$. Their norms cost only bounded mass factors. The Hessian still involves the original groups.

### Two nonadjacent selected vertices

If $S$ is external to a star, (2.7) remains true for $H_r(|S|)$. If one endpoint is missing, integrate it out by (2.3). If both occur, split the neighbors into two nonempty groups separating them. In (3.3) take $A=B=1$ on auxiliary one-point columns and $\delta=1/(2K)$. The denominator is $1/2$ plus twice the bounded row mass, and the partial integrals of $|S|$ are bounded. Apply (2.6) with $\log(4K)\lesssim H$. The same argument with $w=1$ gives (2.7) from (2.6) for any star of at least two bounded edges avoiding $S$.

If $r,s\in P$ are nonadjacent, their full stars have no common edge. Integrate first in $r,s$. Bound remaining factors by a constant times $w=|S|$ when the distinguished edge is outside both stars, or by a constant with $w=1$ otherwise. Cauchy–Schwarz in the remaining variables and in $\mathfrak S$ gives a bound by

$$
C(\mathfrak S H_r(w))^{1/2}(\mathfrak S H_s(w))^{1/2}.
$$

Extra variables have bounded masses. The two estimates yield (2.1).

### A selected triangle and small singular values

In the other case $P$ is a clique. An empty set violates (1.1) since $E$ is nonempty. A singleton violates it because there are no isolated vertices. A two-element clique is an edge. Thus choose distinct $a,b,c\in P$ spanning a triangle. Write $h$ for all other vertices and $D'_j$ for $D_j$ times the product of edges joining $j$ to $h$.

First bound all incident kernels by one, normalizing $S$ by $K$ when needed. Use $w(h)=|S|$ for an entirely external distinguished edge, else $w=1$. Split the outside variables in (3.3) to separate endpoints of the external weight. Restrict the three triangle operators to singular values in arbitrary Borel subsets of $(0,l_0]$, $0<l_0\lesssim1$. The claim (3.4) `eq:short` bounds the resulting absolute expression by

$$
C(1+\beta)^C n_0 l_0\big(H+\log(2+C/l_0)\big)^C .
$$

Intersect the three sets with $(0,l]$, telescope by halving $l$ and change one edge at a time. Every local matrix has finite rank so the limit as $l\downarrow0$ vanishes. Relabel the changing edge as $C(a,c)$ with contribution $\sum_i s_i u_i\otimes v_i$, $l/2<s_i\le l$. The other two edges $A(b,a),B(b,c)$ are truncated to $A_0,B_0$ with singular values at most $l$. Formula (3.5) `eq:ends` gives

$$
P_i(b,h)=\int_{\mathcal X_a}u_i D'_a A_0(b,a)\,d\mu_a,\qquad
Q_i(b,h)=\int_{\mathcal X_c}v_i D'_c B_0(b,c)\,d\mu_c.
$$

By Cauchy–Schwarz in $b,h,i$ the bound is $Cl$ times the product of their $L^2$ norms with weight $w$ and counting in $i$. For a retained mode $\alpha_j f_j\otimes g_j$ of $A$, the coefficient of $P_i$ along $f_j$ is $\alpha_j\langle u_i,D'_a g_j\rangle$. The corresponding entry of $C^*D'_a A^*$ is $s_i$ times this coefficient. With $\delta=\min(1/2,l^2/K)$,

$$
K\delta+s_i^2+\alpha_j^2\le3l^2\le12s_i^2 .
$$

Parseval and (3.3) using the full kernels at $a$ bound the squared norm by the Hessian there. Do the same at $c$ with $B$. Use Cauchy–Schwarz in $\mathfrak S$ and (2.6). At $l=l_0 2^{-j}$ the logarithm is $O(H+\log(2+1/l_0)+j)$. Geometric decay absorbs this polynomial growth. Measurability follows from matrix spectral calculus applied to the truncations. Singular bases are chosen pointwise only. If $S$ is external, take $l_0$ above the three operator norms to conclude.

### The triangle intersects the distinguished edge

Relabel so $C=S$ or $S$ joins $a$ to $k$ outside. Now use $S$ unnormalized. Write $D'_j=D_j U_j$ and let $W(h)$ collect outside-only edges and multipliers. Both $U_b$ and $W$ are bounded. Set

$$
X=A,\quad Y(b,c,h)=B(b,c)U_b(b,h),\quad
Q(a,c,h)=Q_h(a,c)=D'_aD'_c C(a,c)W(h).
$$

The local integral is $\langle X^*D_bY,Q\rangle_{\mathrm{HS}}$. Form $J_0=[X\ Y_0]$ omitting variables unused by $Y$. Put $\eta=1/(2K)$, $\delta=\eta^2/K$. Use the spectral projections $\Pi_A,\Pi_B$ of $A^*A,B^*B$ on $[0,\eta^2]$, and primes for the matching left projections.

**At least one large singular value of $A,B$.** Pair against $Q_>=Q-\Pi_A Q\Pi_B$ with $\Pi_B$ extended by the identity on $h$. By (3.2) the cost is at most

$$
C\sqrt{\mathcal H_\delta(J_0,D_b)}
\big(\|AQ_>\|_{\mathrm{HS}}+\|Q_>Y^*\|_{\mathrm{HS}}
 +\sqrt\delta\|Q_>\|_{\mathrm{HS}}\big).
$$

Use $w=1$ for $C=S$ and $w=|S(a,k)|$ otherwise. By integrating the full stars one obtains

$$
\int_{\mathcal X_h}\|A Q_h\|_{\mathrm{HS}}^2\,dh\lesssim H_a,\qquad
\int_{\mathcal X_{a,b,h}}\frac{|(Q_h B^*)(a,b)|^2}{w}\,d\mu_a\,d\mu_b\,dh
\lesssim H_c(w).
$$

Use $0/0=0$ and include $k$ in the outer integral when necessary. In the first norm use $A\Pi_A=\Pi'_A A$ and contraction. In the second apply $\Pi_A$ as an unweighted contraction first. Then $Q\Pi_BY^*$ integrates $(Q_hB^*\Pi'_B)(a,b)U_b(b,h)$ in $h$. Use $\int w\,dh\lesssim1$ for fixed $a$, Cauchy–Schwarz, and contract in $b$ since $w$ is independent of $b$. The same estimate holds without $\Pi_B$. Finally every retained entry in $Q_>$ has some singular value above $\eta$, so

$$
\eta^2\|Q_>\|_{\mathrm{HS}}^2\le
\int_{\mathcal X_h}(\|AQ_h\|_{\mathrm{HS}}^2+\|Q_hB^*\|_{\mathrm{HS}}^2)\,dh
\lesssim K(H_a+H_c(w)).
$$

The choice of $\delta$ removes the factor $K$ from this error. Apply Cauchy–Schwarz in $\mathfrak S$ and the two vertex bounds.

**Small $A,B$ and large $C\ne S$.** In (3.5) use $A\Pi_A,B\Pi_B$ and restrict to $s_i>\eta$. Apply Cauchy–Schwarz to $s_iP_i$ and $Q_i$. Set $G_a=\int_{\mathcal X_a} A D'_a C\,d\mu_a$ and $\Gamma=\mathbf1_{(\eta^2,\infty)}(C^*C)$. The kernel $\Pi'_A G_a\Gamma$ equals $\sum_{s_i>\eta}s_iP_i(b,h)v_i(c)$. Its squared norm integrated in $h$ is bounded by $H_a$ up to mass factors. For $Q_i$ use (3.3) at $c$ with bounded factors and $K\delta+s_i^2+\sigma^2\le3s_i^2$ for each retained singular value $\sigma$ of $B$. This gives (2.1).

**Remaining part.** Factor out $K$ and replace $S$ by $S/K$. If $C=S$, its new operator norm is $O(1/K)$ by (2.3). Otherwise the remaining $C$ modes have $s_i\le\eta$. Apply (3.4) with $l_0=C_1/K$ for sufficiently large fixed $C_1$. Then $K l_0=C_1$ and the added logarithm is $O(H)$. This exhausts the graph cases.

## 4. Variations in the vertex measures

Vary measures by $(1+t_iD_i)\mu_i$ with kernels fixed, using arbitrary real directions independent of the original multipliers. Write $Q_{ij}$ for the mixed second derivatives of a functional $E$ at zero. For finite changes require $0\le1+D_i\le B_*$ with fixed $B_*\ge2$. The remainder is the total increment minus the linear terms. If each density has expected value one pointwise, the expected increment equals the expected remainder. Only the finite-dimensional matrices are differentiated.

### Bounded products, Lemma 4, `lem:prod`

Take $E=\Phi_\delta(JJ^*)=\Phi_\delta(J^*J)$ by equality of the nonzero Gram spectra and vanishing at zero. Row variation gives $G+tV$ with $G=J^*J$, $V=J^*D J$. This matrix lies between $0$ and $B_*G$ for $0\le t\le1$. The row functional is convex, and Taylor's integral remainder and (2.5) give the lower bound $(2B_*^2)^{-1}b_G^\delta(V)$. The column of a single edge obeys the same bound after transposition.

For each bounded kernel $F_i(x,y_i)$ set $X_i=F_iF_i^*$, $V_i=F_iD_iF_i^*$, $B_i=b_{X_i}^\delta(V_i)$ and $\ell=\log(2/\delta)$. The factorization used for (3.2) gives (4.1) `eq:factor`,

$$
V_i=F_iT_i^*+T_iF_i^*+\sqrt\delta\,E_i,\qquad
\|T_i\|_{\mathrm{HS}}^2+\|E_i\|_{\mathrm{HS}}^2\lesssim B_i.
$$

Lemma 4 gives a simultaneous column remainder at least $-C\ell\sum_iB_i$, pure derivatives $0\le Q_{ii}\lesssim\ell B_i$, and mixed bounds $|Q_{ij}|\lesssim\ell\sqrt{B_iB_j}$ for $i\ne j$. The derivatives allow arbitrary directions.

For the proof put $Y=JJ^*$. A block $M=\prod F_i$ contributes the pointwise product of its Gram kernels $X_i$. Each column measure enters affinely. The linear part $Y_i$ replaces one $X_i$ by $V_i$, hence has form $MN_i^*+N_iM^*+\sqrt\delta\,E_i'$ with both new Hilbert–Schmidt norms $O(\sqrt{B_i})$. For $MM^*\le Y$, $\|Y\|_{\mathrm{op}}\lesssim1$ and $F=F^*$, (4.2) `eq:hbound` asserts

$$
b_Y^\delta(MN^*+NM^*+\sqrt\delta\,F)
\lesssim\ell\|N\|_{\mathrm{HS}}^2+\|F\|_{\mathrm{HS}}^2 .
$$

Use $\|(\lambda I+Y)^{-1/2}M\|_{\mathrm{op}}\lesssim\min(1,\lambda^{-1/2})$. The scalar integrals from $\delta$ to infinity are $\log(1/\delta)+1$ for $\min(1,\lambda^{-1})/\lambda$ and $1$ for $\delta/\lambda^2$. This gives the pure bound.

For $R=\log(I+Y/\delta)$ use $RMM^*R\lesssim\ell^2Y$, $R^2\lesssim Y/\delta$ and $0\le R\le Y/\delta$. Bounded diagonal of the kernel of $Y$ yields operator norm and row norms of $RM$ bounded respectively as $\|R\|_{\mathrm{op}}\lesssim\ell$ and $\sup_x\|(RM)(x,\cdot)\|_2\lesssim\ell$. The row norm of $R$ is $O(\delta^{-1/2})$ and its kernel supremum is $O(\delta^{-1})$. For a term of degree at least two use (4.1) at two changed columns. The other increments are bounded multipliers for finite changes.

* On opposite sides, a trace pairing with $R$ is bounded by the operator bound and two Hilbert–Schmidt norms.
* On the same side, integrate the product of the two row norms of $T_i,T_j$ against the uniform row bound for $RM$.
* For one error use the row estimate for $R$ to cancel $\sqrt\delta$. For two, its supremum cancels $\delta$.

Each pairing is $O(\ell\sqrt{B_iB_j})$. Convexity of $\Phi_\delta$ bounds the remainder from below by the pairing of the higher terms with $R$. For mixed derivatives there are exactly two changed factors in this term, none across different blocks. The other term is a polarized Hessian bounded by $\sqrt{Q_{ii}Q_{jj}}$.

For a **single bounded edge** the alternative functional $E=\int_{\mathcal X_y}|\int_{\mathcal X_x}F(x,y)\,d\mu_x|^2\,d\mu_y$ is affine in the column. Its row remainder and half the row second derivative both equal $H_r$ for the specified direction.

### The resolvent, Lemma 5, `lem:rare`

For the unnormalized $S(x,y_0)$ let $C=\prod_{j=1}^dF_j(x,y_j)$ with $|F_j|\le1$. If $d=0$ take $C=1$ on a one-point column probability space. Form the single-edge Hessians $B_j$ as above for $F_0=S/K$ and $F_j$, $j>0$, with $\delta=(2K)^{-4}$. Set

$$
X=SS^*,\qquad Y=CC^*,\qquad R=(I-\lambda X)^{-1},
\qquad P(X)=XR,\qquad E_\lambda=\operatorname{tr}(YP(X)).
$$

Choose $0<\lambda_*\le1$ independent of $K$ so $\lambda_* X$ has both absolute partial integrals at most $1/4$ under all permitted finite changes, including a prior row change. This follows by composition and (2.3). The operator norm is then at most $1/4$. For $0<\lambda\le\lambda_*$ the Neumann series gives bounded partial integrals for $|P(X)|$ and a kernel bound $O(K)$. Since $0\le P(X)\le2X$, (4.3) `rare:size` follows by bounding $2\|S^*C\|_{\mathrm{HS}}^2$ using $|C|\le1$ and (2.3),

$$
0\le E_\lambda\lesssim\int_{\mathcal X_{x,y_0}}|S|\,d\mu_x\,d\mu_{y_0}.
$$

For row density $1+tD$ in $[0,B_*]$ put $A_t=S^*(I+tD)C$, $N_t=I-\lambda S^*(I+tD)S$. Then $3I/4\le N_t\le I$. In the original coordinates $E_\lambda(t)=\operatorname{tr}(A_t^*N_t^{-1}A_t)$ is the supremum over $Z$ of $2\operatorname{Re}\operatorname{tr}(Z^*A_t)-\operatorname{tr}(Z^*N_t Z)$, hence convex even when cell masses vanish. At $Z=N_0^{-1}A_0$, the residual is $t S^*D R C$ and completing the square leaves $t^2\|N_t^{-1/2}S^*D R C\|_{\mathrm{HS}}^2$. Both $E_\lambda''(0)/2$ and, for $|D|\le1$, the centered difference $(E_\lambda(1)+E_\lambda(-1))/2-E_\lambda(0)$ dominate $\|S^*D R C\|_{\mathrm{HS}}^2$.

For simultaneous column changes let $U=SD_0S^*$ and $B=\sum_{j=0}^d B_j$. Then $\delta\|U\|_{\mathrm{HS}}^2\lesssim B_0$ by (3.1). Write the change in $Y$ as $V+W$, linear and higher parts respectively. By (4.1), $V=CT^*+TC^*+\sqrt\delta\,Z'$ with $\|T\|_{\mathrm{HS}}^2+\|Z'\|_{\mathrm{HS}}^2\lesssim B$. For $j>0$ the squared kernel of $V_j=F_jD_jF_j^*$ integrated against $|P_1(x,x')|\,d\mu_x\,d\mu_{x'}$ is $O(B_j)$ for $P_1=P(X)$ or $P(X+U)$. Use the bounded partial integrals for the two main terms of (4.1) and $\delta\|P_1\|_\infty\lesssim1$ for the error. Thus $|\operatorname{tr}(WP_1)|\lesssim B$ by Cauchy–Schwarz on two changed factors.

With $R_1=(I-\lambda(X+U))^{-1}$ and $J=P(X+U)-P(X)$ one has $J=R_1 U R=R U R_1$ and $J-RUR=\lambda J R_1^{-1}J$. The column remainder is exactly

$$
\operatorname{tr}(WP(X+U))+\operatorname{tr}(VJ)
 +\lambda\operatorname{tr}(YJ R_1^{-1}J).
$$

The last term dominates $3\lambda\|JC\|_{\mathrm{HS}}^2/4$, while the middle term has modulus $O(\sqrt B\|JC\|_{\mathrm{HS}}+B)$ since $\|J\|_{\mathrm{HS}}\lesssim\|U\|_{\mathrm{HS}}$. Young gives the lower bound $-C_1\lambda^{-1}B$.

For arbitrary column directions $Q_{jj}=0$ at $j>0$, $Q_{00}=2\lambda\operatorname{tr}(YRURUR)\gtrsim\lambda\|RURC\|_{\mathrm{HS}}^2$, $|Q_{0j}|\lesssim\sqrt{B_j}(\|RURC\|_{\mathrm{HS}}+\sqrt{B_0})$ and $|Q_{ij}|\lesssim\sqrt{B_iB_j}$ for $0<i<j$. These follow from the same estimates with no other increments. Hence all pure derivatives are nonnegative and for $M\ge1$ Young gives (4.4) `rare:column`,

$$
\sum_j Q_{jj}-M\sum_{i<j}|Q_{ij}|
\ge-C_1M^2\lambda^{-1}\sum_jB_j .
$$

### Removing the resolvent

Here $H_r=\|S^*D_r C\|_{\mathrm{HS}}^2$. Let $m_0=\lceil\log_2(2K)\rceil$. For $0\le j\le m_0$ take

$$
\lambda_j=\frac{\lambda_*}{3}(1+m_0^{-2}-\cos(j\pi/m_0)),\qquad
c_j=\prod_{k\ne j}\frac{-\lambda_k}{\lambda_j-\lambda_k}.
$$

These increasing nodes lie in $(0,\lambda_*]$, with $\lambda_j^{-1}\lesssim m_0^2\lesssim H^2$. The signs of the Lagrange coefficients at zero are $(-1)^j$. The polynomial $T_{m_0}(1+m_0^{-2}-3\lambda/\lambda_*)$ has precisely these values at the nodes. Interpolating it at zero gives $\sum_j|c_j|=T_{m_0}(1+m_0^{-2})\le\cosh\sqrt2$ by $\cosh x\ge1+x^2/2$.

For $R_j=(I-\lambda_jX)^{-1}$, the constant term is reproduced and powers $1$ through $m_0$ cancel. The geometric series gives $\sum_j c_jR_j-I=XT$ with $T=\sum_j c_j\lambda_j(\lambda_jX)^{m_0}R_j$ and $\|T\|_{\mathrm{op}}\lesssim4^{-m_0}$. The error $S^*D XTC=(S^*D S)S^*TC$ has squared Hilbert–Schmidt norm bounded by $C_1K^{-4}\|S^*D S\|_{\mathrm{HS}}^2$ since $4^{-2m_0}\le K^{-4}$. Use (3.1) on the normalized kernel and weighted Cauchy–Schwarz on the sum to obtain (4.5) `eq:recoverrow`,

$$
\|S^*DC\|_{\mathrm{HS}}^2
\lesssim\sum_j|c_j|\|S^*D R_j C\|_{\mathrm{HS}}^2+
 b_{F_0^*F_0}^\delta(F_0^*D F_0).
$$

### Size and motion of the weights

Use $\bar\nu_i=\nu_i$ for the discrete model. For the continuous model allow $\nu_i$ of variance $\alpha_i t^2$, $1\le\alpha_i\le2$, and use $d\bar\nu_i=G_t(x_i-p_i)\,dx_i$ with $G_t(v)=c\,t^{-1}(1+|v|/t)^{-6}$ of integral one. This majorizes the Gaussian times any fixed polynomial in the scaled displacement, up to a constant. Demand the same weight inequalities with $\bar\nu_i$ and put $\bar\mu_i=\gamma_i\bar\nu_i$. Set $\ell=\log(2/\delta)$ for the trace functional and $\ell=1$ for the scalar and resolvent functionals.

The budget quantity is

$$
B=m-\tau+\sum_{i=a,b}\int_{\mathcal X_i}(w_i-\tau/2)\,d\bar\nu_i.
$$

Condition (4.6) `eq:budget` bounds $\sum_{Q\in\mathcal Q_k}\pi(Q)B(Q)$ for each $0\le k\le n+1$, or $\int_{\mathbb R^2}B(t,z,y)\,dz$ for each $t>0,y\in\mathbb R^V$, by $C n_0 H^2$. Under this condition the same averages of $mE$ are bounded by $C\ell n_0 H^2$. For the resolvent use (4.3) and projection of the distinguished edge. For the scalar use Cauchy–Schwarz, and for the trace use $\Phi_\delta(X)\lesssim\ell\operatorname{tr}X$ on bounded spectra. Each squared product kernel is bounded by the square of any one factor, and for a bounded factor on $ij$,

$$
m\|F\|_{\mathrm{HS}}^2\lesssim m-\tau+
 \tau(\nu_i\otimes\nu_j)(E_{ij})+
\sum_{v\in\{i,j\}\cap\{a,b\}}\int_{\mathcal X_v}(w_v-\tau/2)\,d\nu_v .
$$

Split $m=(m-\tau)+\tau$, then split exceptional densities as $\tau/(2m)+(w_v-\tau/2)/m$ and integrate in the other variable first. Edge projection and $\tau n_*=n_0/2$ finish the bound.

Write dots for a variation $\partial$ acting only on the weights, including their occurrences in $S$ and $\gamma_i$. Keep $\nu_i$ fixed. Define $e=(|\dot m|+\sum_{i=a,b}\int_{\mathcal X_i}|\dot w_i|\,d\bar\nu_i)/m$. The common motion estimate (4.7) `eq:motion` is

$$
|\partial(mE)|\lesssim \ell m e.
$$

In the Gaussian setting let $Z_i=t\partial_{p_i}\log g_{\alpha_i t^2}(x_i-p_i)=(x_i-p_i)/(\alpha_i t)$. Write $A_i,Q_{ii}$ for the first and second variations in direction $Z_i\mu_i$ with weights held fixed. Since the densities $\gamma_i$ are cellwise constant, the cell mean of $Z_i$ is unchanged by weight variation. With uniformly bounded logarithmic derivatives of $m,w_a,w_b$, (4.8) `eq:mixedmove` gives

$$
|\partial(m A_i)|\lesssim m(\ell e+\sqrt{\ell e Q_{ii}}).
$$

The underlying bounds are $(1+|Z_i|^2)d\mu_i\lesssim d\bar\mu_i$ and $\int|\dot w_j|/w_j\,d\bar\mu_j\le e$.

* For the scalar functional expand the square in two row variables and one column variable. Each derivative inserts a logarithmic derivative of a weight or a single $Z_i$. Bounded masses give both estimates.
* In the Neumann expansion of the resolvent the $j$th trace contains $2j+2$ copies of $S$ on an alternating path after bounding the two $C$ factors by one. Absorb a possible $Z_i$ into the enlarged measure. Fix the variable with a logarithmic derivative and integrate from the path ends by (2.3), then use the $e$ bound. There are $O((j+1)^2)$ derivative choices, so $C_1^{j+1}(j+1)^2me$ sums against $\lambda^j$ after decreasing $\lambda_*$ by a fixed factor.
* For the trace absorb the square roots of varying densities into $J$. Then $|\dot J|$ on a block is bounded up to constants by $|\dot m|/m$ plus the $|\dot w_j|/w_j$ for exceptional variables present. The operator $P=\log(I+JJ^*/\delta)J=J\log(I+J^*J/\delta)$ has row and column $L^2$ norms $O(\ell)$ by the diagonal argument of Lemma 4. Integrating other variables first in $2\langle P,\dot J\rangle_{\mathrm{HS}}$ proves (4.7). Bounded logarithmic derivatives further give $\|\dot J\|_{\mathrm{HS}}^2\lesssim e$. Take $(G,V)=(J^*J,J^*Z_iJ)$ for a row or $(JJ^*,JZ_iJ^*)$ for a column, with zero multiplier on blocks omitting that column. The derivative of $A_i$ is the polarized Hessian on $\dot G,V$ plus $\operatorname{tr}(\log(I+G/\delta)\dot V)$. By (4.2) and Cauchy–Schwarz the first term is $O(\sqrt{\ell e Q_{ii}})$. In the trace term use the row or column estimate for $P$. When $Z_i$ and the weight derivative hit the same variable use $|Z_i|\,d\mu_i\lesssim d\bar\mu_i$ there, otherwise Cauchy–Schwarz in the other variables. This costs $O(\ell e)$ and $|A_i|\lesssim\ell$ handles the prefactor derivative.

## 5. Discrete summation and Theorem 1

Use the ancestors of every box through generation $n+1$, including the box itself. Set

$$
w_{a,Q}(x_a)=\max\big(\tau/2,\max_{Q'\supseteq Q}
    \mathbb E_{I_b(Q')}u(x_a,\cdot)\big),
\qquad
m_Q=\max_{Q'\supseteq Q}\max\big(\tau,\mathbb E_{I_a(Q')}w_{a,Q'},
                                      \mathbb E_{I_b(Q')}w_{b,Q'}\big).
$$

Define $w_b$ by interchanging endpoints. All these weights increase weakly along chains. The current box gives the required local inequalities.

For one-dimensional $q$-adic maximal operators on the distinguished square, $w_a\le\max(\tau/2,M_bu)$ and symmetrically for $w_b$. Also $m_Q\le\max(\tau,\tau/2+M_aM_bu,\tau/2+M_bM_au)$. For $0<\lambda<1$ the distribution bound is $C n_0/\lambda$ for one maximal operator and $C n_0\log(2/\lambda)/\lambda$ for either composition. For the latter, discard values of the inner maximal function below $\lambda/2$, integrate its upper tail and apply weak type $(1,1)$ to the rest. Integrating from $\tau/2$ and using uniform edge projection proves (4.6) even at the leaves. Distinct floors for $m$ and $w_i$ ensure the positive part of $m-\tau$ uses only that tail.

**Two successive changes.** For a child $Q'$ of $Q$ first refine the measures with parent weights and parent kernels to get $E_{Q\to Q'}$, then move the weights. Linear interpolation preserves their inequalities up to a fixed factor $q$ for parent averages restricted to children. By (4.7) and monotonicity,

$$
|m_{Q'}E_{Q'}-m_QE_{Q\to Q'}|
\lesssim\ell\left(\Delta m+\sum_{i=a,b}
  \int_{I_i(Q')}\Delta w_i\,d\nu_{i,Q'}\right).
$$

The conditional child expectation of the parentheses is $\mathbb E_{Q'|Q} B(Q')-B(Q)$, since each single digit is uniform. Summing with weights $\pi(Q)$ telescopes to a leaf budget minus the root budget. The same telescope for $m_QE_Q$ and the fixed-scale bound give (5.1) `eq:dyadinc`,

$$
\sum_{Q\ \mathrm{nonleaf}}\pi(Q)m_Q
 \mathbb E_{Q'|Q}(E_{Q\to Q'}-E_Q)
\lesssim \ell n_0H^2 .
$$

**Reveal the row first.** Write $E_Q^r$ after only the row refinement. Each child density is $q\mathbf1_{I_i(Q')}$ relative to its parent measure with frozen weights. The row density has mean one pointwise. Every neighboring digit is uniform conditional on the row by (1.3). The two linear terms in the Taylor expansions thus vanish in expectation, the second conditionally. Joint independence of the columns would be a stronger assumption.

For a single bounded edge the row and column remainders are nonnegative and control their Hessians. Apply (5.1) separately to each such edge of the star with $B_*=q$. The weighted sum of the expected $\sum_i B_i$ after the row change is $O(\ell n_0H^2)$, where the column directions are $q\mathbf1_{I_i(Q')}-1$. These are exactly the quantities needed for the next step. Subtract the column lower bounds in Lemmas 4 and 5 from (5.1). For the scalar functional use affinity. The weighted sum of $\mathbb E_{Q'|Q}(E_Q^r-E_Q)$ is bounded by $C n_0H^2$ times the following factors.

| Functional | Factor |
| --- | --- |
| $\Phi_\delta$ | $\ell^2$ |
| Scalar | $1$ |
| $E_\lambda$ | $\lambda^{-1}H$ using $\delta=(2K)^{-4}$ in the single-edge Hessians |

**Recover the multipliers.** On row digits $d$ the two probability laws $(1\pm\sigma_{r,Q}(d))/q$ are nonnegative by the size bound and sum to one by the uniform mean-zero condition. They average to the ordinary uniform law. Their barycenters of row measures have densities $1\pm D_r$ relative to the changed parent measure. No cancellation with respect to $\mu_r$ is assumed. By row convexity,

$$
\mathbb E_{Q'|Q}(E_Q^r-E_Q)\ge
 \tfrac12(E(1)+E(-1))-E(0)
$$

for the variation $1+tD_r$. The Taylor bound gives (2.6). Use the scalar functional for one bounded edge, and §3 for two or more bounded edges avoiding $S$. For a star containing $S$, Lemma 5 and (4.5) give $O(n_0 H^5)$ for $\mathfrak S H_r$. Indeed $\sum_j|c_j|\lesssim1$, $\lambda_j^{-1}\lesssim H^2$ and the last Hessian in (4.5) costs $O(n_0H^4)$. This proves (2.7). The graph argument and the strong-type reduction complete the source proof of Theorem 1.

## 6. Continuous summation and Theorem 2

### Nontangential weights

Use $\mathcal M f(t,p)=\sup_{r\ge t,\ \|q-p\|_\infty\le r-t} f(r,q)$ on one or two center coordinates. Set

$$
f_a(r,x_a,p_b)=\int_{\mathbb R} G_r(x_b-p_b)u(x_a,x_b)\,dx_b,
\qquad w_a=\max(\tau/2,\mathcal M f_a)
$$

at fixed $x_a$, and likewise for $w_b$. For $\{i,j\}=\{a,b\}$ put

$$
f(r,p_a,p_b)=\max_{i=a,b}\int_{\mathbb R}G_r(x_i-p_i)w_i(r,x_i,p_j)\,dx_i,
\qquad m=\max(\tau,\mathcal M f).
$$

The current scale and center give the weight inequalities for $\bar\nu_i$. Integrating over annuli bounds a shifted convolution by $G_r$ with displacement at most $r$ by a constant times the one-dimensional Hardy–Littlewood maximal operator. A nested displacement at scale $s\ge r\ge t$ is at most $(s-r)+(r-t)\le s$. Thus the maximal function bounds in §5 hold up to constants, now on $\mathbb R^2$. Integrate the weak-type tails above a fixed multiple of $\tau$ and use $m,w_i\le1$. This gives (6.1) `eq:sup`,

$$
\begin{aligned}
&\int_{\mathbb R^2}\sup_{t>0}(w_a-\tau/2)\,dx_a\,dp_b+
 \int_{\mathbb R^2}\sup_{t>0}(w_b-\tau/2)\,dx_b\,dp_a\\
&\qquad +\int_{\mathbb R^2}\sup_{t>0}(m-\tau)\,dp_a\,dp_b
 \lesssim n_0H^2 .
\end{aligned}
$$

The change from $z$ to $(p_a,p_b)$ at fixed $y$ and the normalization of $G_t$ in the free center prove (4.6).

For $v=w_a,w_b,m$ let $d=1,1,2$ respectively. Cone inclusion and $G_{r+h}\ge(1+h/r)^{-1}G_r$ imply for $h\ge0$,

$$
v(t+h,p+k)\le v(t,p)\quad(\|k\|_\infty\le h),\qquad
v(t+h,p)\ge (1+h/t)^{-d}v(t,p).
$$

For the second inequality move $(r,q)$ to $(r+h,q)$ first for each $w_i$, then for $m$. Bracketing nearby values by $v(t\pm h,p)$ gives local Lipschitz continuity. At differentiability points choose directions of the coordinate signs to obtain $\sum_j|\partial_{p_j}v|\le-\partial_t v\le dv/t$. Add the expressions defining $e$ for the weight derivatives $t\partial_t,t\partial_{p_a},t\partial_{p_b}$. Then $e\lesssim1$ and (6.2) `eq:variation` states

$$
\int_0^\infty\sup_{y\in\mathbb R^V}
 \int_{\mathbb R^2}m e\,dz\,\frac{dt}{t}\lesssim n_0 H^2 .
$$

The center integral is independent of $y$ after the same invertible change. For $w_a$ first integrate $G_t$ in $p_a$. The integral of $-\partial_t w_a$ in scale is bounded by $\sup_t(w_a-\tau/2)$ by absolute continuity on compact intervals and monotonicity. The other weights use the other terms of (6.1).

### Integration by parts on the center plane

Work with $g_i=g_{\alpha_i t^2}(x_i-p_i)$, $1\le\alpha_i\le2$. Freeze the weights in the definitions of $A_i,Q_{ij}$ for the directions $Z_i\mu_i$. Let $P_i$ be the first variation in direction $\gamma_i t^2\partial_{p_i}^2 g_i\,dx_i$. Outside the star all variations vanish. At fixed weights (6.3) `eq:center` gives

$$
t\partial_{p_j}E=A_j,\qquad
t\partial_{p_j} A_i=Q_{ij}+\mathbf1_{\{i=j\}}P_i.
$$

The second term differentiates the direction itself. Each $Q_{ii}\ge0$.

For justification of the integrations, $z\mapsto(p_a,p_b)$ is invertible at every fixed shift, so exceptional sets for first derivatives pull back to null sets even at $\beta=0$. On a compact positive scale interval the inputs use bounded cells. In the case $C=1$ restrict the row to the support of $S$ since $P(X)$ vanishes elsewhere. Gaussian cell masses and their square roots have derivatives bounded by their respective values times polynomials in the centers. Weight logarithmic derivatives are uniformly bounded on that scale interval. Every nonzero block retains decay along an edge $rj$. The bounds on $mE,mA_i$ and their first derivatives have the form of a polynomial in the centers times $\sum_{j\in I}\exp(-c(p_r^2+p_j^2))$. For this justification alone the constants can depend on the input grid, scale interval, $\delta,\tau$. Edge transversality leaves at most polynomial growth in $y$ after integration in $z$. This permits spatial cutoffs and local absolute continuity in scale, with Gaussian integration for $\beta>0$.

Write $\langle f\rangle_t=\int_{\mathbb R^2\times\mathbb R^V} f\,d\omega_t$. The identities $t\partial_t g_i=\alpha_i t^2\partial_{p_i}^2g_i$ and $t\partial_t d_t=\beta t^2\Delta_y d_t$ for the product shift density $d_t$ at $\beta>0$ give (6.4) `eq:noise`,

$$
t\frac{d}{dt}\langle mE\rangle_t
=\left\langle\sum_i(m\alpha_i P_i+\beta t\partial_{y_i}(m A_i))\right\rangle_t
 +O((1+\sqrt\beta)\ell\langle me\rangle_t).
$$

Apply (4.7) to direct weight changes. Integrate the shift density by parts once, giving the factor $mA_i+O(\ell me)$ against $-\beta t\partial_{y_i}d_t$. Integrate only the main term by parts again. The error uses $\|\beta t\partial_{y_i}d_t\|_1\lesssim\sqrt\beta$ and independence of the $z$ integral of $me$ from $y$. At $\beta=0$ set $y=0$ and omit the shift derivatives.

Choose $v_r$ parallel to $L_r^{\mathsf T}$ with $L_r v_r=\alpha_r+\beta$. For each $i\in I$ solve $L_i v_i=\alpha_i+\beta$ and $L_r v_i=-L_i v_r$. Condition (1.5) gives a unique solution with $\|v_i\|\lesssim1+\beta$ including the chosen $v_r$. Then $\mathcal L_i=v_i\cdot\nabla_z-\beta\partial_{y_i}$ has $\mathcal L_i p_i=\alpha_i$ and $\mathcal L_i p_j=L_j v_i$ for $j\ne i$. Equations (6.3), (4.8) give

$$
t\mathcal L_i(m A_i)
=m\left(\alpha_i P_i+\alpha_iQ_{ii}+\sum_{j\ne i}(L_jv_i)Q_{ij}\right)+R_i,
$$

where $|R_i|\lesssim(1+\beta)m(\ell e+\sqrt{\ell e Q_{ii}})$ and Young gives $|R_i|\le m Q_{ii}/2+C(1+\beta)^2\ell me$. Since the $z$ derivatives integrate to zero, replace $\beta\partial_{y_i}$ in (6.4) by $-\mathcal L_i$. The $P_i$ terms cancel, as do the row–column terms since $L_i v_r+L_r v_i=0$. Use $\alpha_i\ge1$, integrate in $dt/t$, control boundaries by (4.6) and size, and use (6.2) for the error. This gives (6.5) `eq:heat`,

$$
\int_{t_0}^{t_1}\left\langle m\left(\tfrac12\sum_i Q_{ii}
 +\sum_{i<j,\ i,j\in I}(L_i v_j+L_j v_i)Q_{ij}\right)\right\rangle_t\frac{dt}{t}
\lesssim(1+\beta)^2\ell n_0H^2.
$$

For a single bounded edge there is no mixed column pair. Thus $\mathfrak S B_i\lesssim(1+\beta)^2\ell n_0H^2$ at the same weights and variances. Lemma 4 controls all column pairs for a product using $2\sqrt{B_iB_j}\le B_i+B_j$. For the resolvent use half of (4.4) with $M\ge1$ dominating twice every absolute mixed coefficient and $M=O(1+\beta)$. Use $\delta=(2K)^{-4}$ on the auxiliary edges. The resulting bounds are

| Functional | Upper bound on $\mathfrak S Q_{rr}$ up to a fixed constant |
| --- | --- |
| Bounded products | $(1+\beta)^3\ell^2 n_0 H^2$ |
| Resolvent | $(1+\beta)^4\lambda^{-1}n_0H^3$ |
| Scalar | $(1+\beta)^2n_0H^2$ |

Finally take $\alpha_r=1$ and $\alpha_i=2$ for the other vertices. Let $J$ have all original variances $2t^2$ and $\widetilde J$ the changed row. The weights do not change. Since $h_{t^2}(x-p)=-t\partial_p g_{t^2}(x-p)$,

$$
J^*D_rJ=-\widetilde J^*Z_r\widetilde J,\qquad
\widetilde J^*\widetilde J\le\sqrt2\,J^*J.
$$

Inequality (2.5) gives the comparison of the two Hessians with factor two, proving (2.6). The row integral in $H_r$ changes sign, preserving its square. Apply (4.5) in the changed row measure when $S$ occurs, using Lemma 5 on each resolvent and (6.5) for $S/K$ directly. This costs $O((1+\beta)^4 n_0 H^5)$. For a single bounded edge use the scalar estimate and for more bounded edges use §3. This gives (2.7), hence Proposition 3 by §§2–3.

### General kernels

Fix $z,T$ temporarily and suppress the subscripts on $\varphi$. By (1.6) write $\varphi=(\prod_{i\in P}\partial_i)\psi$ with $\psi$ uniformly Schwartz. Integrate once from $-\infty$ in each selected coordinate, using the negative of the integral to $+\infty$ for positive arguments to get rapid decay. Fubini preserves the remaining cancellations. These operations preserve measurability in the parameters.

Let $H_t(v)=\prod_{i\in P} h_{t^2}(v_i)\prod_{i\notin P}g_{2t^2}(v_i)$. For the Fourier transform with phase $-2\pi\mathrm i x\cdot\xi$, its multiplier is $q(t\xi)$, where this local use of $q$ denotes the function

$$
q(v)=\left(\prod_{i\in P}2\pi\mathrm i\,v_i\right)
\exp\left(-2\pi^2\sum_{i\in P}v_i^2-4\pi^2\sum_{i\notin P}v_i^2\right).
$$

Take a smooth compactly supported cutoff $\chi_0$ equal to one near zero, and $\chi_j(v)=\chi_0(v)-\chi_0(2v)$ for each $j\ge1$. Define

$$
b_j(v)=\chi_j(v)\widehat\varphi(2^j v)/q(v)
$$

by continuous extension. The selected coordinate factors cancel, leaving $2^{j|P|}\widehat\psi(2^jv)$ times a fixed smooth compactly supported factor. At $j>0$ the support avoids a neighborhood of zero. For any multi-index $\alpha$ and $M$ the derivative bound is $C_{\alpha,M}2^{j(|P|+|\alpha|-M)}$ there. Derivatives for $j=0$ are uniformly bounded. Choose sufficiently many derivatives and decay orders in this estimate and integrate by parts in Fourier inversion to obtain $|\check b_j(y)|\lesssim_M 2^{-j}(1+\|y\|)^{-M}$ for any desired $M$.

Put $t_j=2^{-j}T$. The identity $\sum_{j=0}^J q(t_j\xi)b_j(t_j\xi)=\chi_0(2^{-J}T\xi)\widehat\varphi(T\xi)$ telescopes. Since the $L^1$ norm of $H_t$ is constant in $t$, and the other factors have summable norms, Fourier uniqueness gives an absolutely convergent $L^1$ series,

$$
T^{-N}\varphi(\cdot/T)
=\sum_{j\ge0} H_{t_j}*(t_j^{-N}\check b_j(\cdot/t_j)).
$$

For any $A>0$ choose $M>2A+N$. Then

$$
t_j^{-N}|\check b_j(y/t_j)|
\le C_A 2^{-j}\int_1^\infty \beta^{-A}
              \prod_i g_{\beta t_j^2}(y_i)\,\frac{d\beta}{\beta}.
$$

Indeed restrict the positive integral to $[B,2B]$ with $B=1+\|y\|^2/t_j^2$. There the exponential is bounded below and the remaining factor is comparable to $t_j^{-N} B^{-A-N/2}$ after integration in $d\beta/\beta$.

For bounded compactly supported inputs insert the convolution series into (1.7). Take the triangle inequality in $y$ after integrating against $H_{t_j}(x-Lz-y)$ in $x$, keeping that cancellation intact. The bound just proved is uniform in $z,T$. By Tonelli, Proposition 3 and $dT/T=dt_j/t_j$, the price beyond the norm product is bounded by

$$
C_A\left(\sum_{j\ge0}2^{-j}\right)
   \int_1^\infty\beta^{-A}(1+\beta)^C\,\frac{d\beta}{\beta}.
$$

Choose $A>C$ with $C$ from the Gaussian model. This fixes finitely many Schwartz seminorms, independent of the family. For arbitrary inputs take simultaneous $L^{p_e}$ approximations. For fixed $z,T$ the kernel is bounded by a constant depending on these parameters times $\prod_i(1+|x_i|)^{-2}$. Apply Hölder to the telescoping multilinear difference on that product measure to obtain convergence of the local integrals. Fatou on the nonnegative outer integrand proves (1.7).

## Points to check when comparing a formal statement

* Keep the universal quantifier over legal laws and over signs or kernel families inside the choice of constants. Include all finite graphs with the stated properties, arbitrary orderings of edge arguments and all real exponents in the open range.
* Distinguish the discrete child law, the independent local average and the changed measures. The changed measures have bounded mass and need not be probabilities.
* Preserve finite and infinite limits separately. In particular a finite tree bound must be uniform in depth. A scale-truncated bound must be uniform in both positive endpoints.
* For every budget or Hessian bound record whether it applies before or after row refinement, and whether $S$ or $S/K$ occurs. In the triangle case the configuration with exactly one endpoint of the distinguished edge on the triangle is essential.
* A proof assuming the vertex estimates, the restricted bounds or the Gaussian proposition establishes an implication. To obtain the paper's conclusions without additional hypotheses one must also prove the assumptions and their applicability to the original local forms.
