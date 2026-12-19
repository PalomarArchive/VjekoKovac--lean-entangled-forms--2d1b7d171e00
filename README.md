# Entangled singular integral forms associated with undirected graphs

**Theorem 2 · Lean 4.35.0 · Vjekoslav Kovač**

This repository proves the continuous estimate (1.7) of the manuscript dated 16 December 2026. The proof covers the full open Hölder range and arbitrary admissible families of Schwartz kernels. [Solution.lean](Solution.lean) proves

```lean
theorem continuous_graph_bound (G : Graph V E) (L : Forms V) (p : E → ℝ) :
    TheoremTwoAE G L p
```

[Challenge.lean](Challenge.lean) gives an independent specification using only Mathlib. [GraphCompletion.lean](Entangled/GraphCompletion.lean) defines `TheoremTwoAE` in the solution. [GraphConclusion.lean](Entangled/GraphConclusion.lean) proves the Gaussian graph estimate used in the proof. The main theorem has no Gaussian or finite-grid hypothesis.

## Statement

Let $G=(V,E)$ be a finite simple undirected graph with at least two edges and no isolated vertices. Order the endpoints of every edge, write $N=|V|$, and put $\mathcal F(x)=\prod_{e=ij}F_e(x_i,x_j)$. Let $1<p_e<\infty$ and $\sum_e 1/p_e=1$. Suppose the real linear forms $L_i$ on $\mathbb R^2$ satisfy $\det(L_i,L_j)\ne0$ on every edge.

Choose $P\subseteq V$ contained in no edge. For $z\in\mathbb R^2$ and $T>0$, let $\varphi_{z,T}$ be Schwartz functions on $\mathbb R^V$ with jointly Lebesgue measurable evaluation and uniformly bounded Schwartz seminorms. At every $z,T$, integration in each coordinate of $P$ separately must give zero for every fixed choice of the other coordinates. Then for arbitrary complex inputs $F_e\in L^{p_e}(\mathbb R^2)$,

$$
\int_0^\infty\int_{\mathbb R^2}
\left|\int_{\mathbb R^V}\mathcal F(x)\,T^{-N}
\varphi_{z,T}\!\left(\frac{x-Lz}{T}\right)\,dx\right|dz\,\frac{dT}{T}
\le C\prod_{e\in E}\|F_e\|_{L^{p_e}(\mathbb R^2)} .
$$

For fixed $G,L,p$ there is a finite order $d$. For every $B\ge0$, one $C\ge0$ works simultaneously for every such $P$, family and input tuple for which the seminorms of weight and derivative orders at most $d$ are bounded by $B$. Joint evaluation is measurable for the completion of the positive-scale Lebesgue product. The cancellation and seminorm hypotheses hold pointwise in the parameters.

## Proof map

The [proof guide](blueprints/proof.md) follows the argument from the real tables to the continuous estimate. The real table estimate is uniform in the window, box size, mesh and prescribed supports. With $s_0,s_*$ the least and greatest support areas and $H=\log(4s_*/s_0)$, its normalized bound is $C_{G,L}(1+\beta)^4s_0H^5$ for $\beta>1$.

| Step | Where to read |
| --- | --- |
| Cone weights, enlarged cell densities and variation | [ShiftBudget.lean](Entangled/ShiftBudget.lean) and [§4.3 guide](blueprints/section43.md) |
| Differentiation on the centre plane and both vertex estimates | [§6.2 guide](blueprints/section62.md) and [WindowVertex.lean](Entangled/WindowVertex.lean) |
| Nonadjacent pairs, triangle spectral sums and the distinguished edge | [§3 guide](blueprints/section3.md) and [GraphConclusion.lean](Entangled/GraphConclusion.lean) |
| General kernels, interpolation and exhaustion | [GeneralKernels.lean](Entangled/GeneralKernels.lean) and [ContinuousGrid.lean](Entangled/ContinuousGrid.lean) |
| Completed joint measurability | [GraphCompletion.lean](Entangled/GraphCompletion.lean) |

Theorem 2 is the only main result. The argument needs positive shift variances above one. The standalone zero-variance Gaussian proposition and the dyadic Theorem 1 are outside this result.

## Checking the repository

With the pinned Lean toolchain active, run these commands from the repository root.

```bash
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
lake build Entangled Challenge Solution
lake env lean scripts/statement.lean
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
bash scripts/verify-comparator.sh comparator.json
```

The last command requires Linux with working Bubblewrap isolation. [Lean build](.github/workflows/lean.yml) runs on pushes, pull requests and manual dispatches. See the [verification record](docs/verification.md) for the actual local commands, the trusted-tree limitation and the [axiom reports](reports/axioms.log). The one specification placeholder in Challenge is isolated from the proof.

## Attribution

Vjekoslav Kovač is the author of the manuscript and the formalization. The manuscript credits ChatGPT-6.3 Astra with the mathematical proofs. OpenAI GPT-6 (Codex) wrote the Lean code and documentation and performed the identified [AI reviews](docs/review.md). See [formalization.yaml](formalization.yaml), [NOTICE](NOTICE) and the [Apache 2.0 licence](LICENSE).
