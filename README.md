# Entangled singular integral forms associated with undirected graphs

**Theorem 2 · Lean 4 · work in progress**

Vjekoslav Kovač, 16 December 2026 manuscript, equation (1.7).

The two vertex estimates of §2.3 now follow from the §6.2 heat argument for real Gaussian tables at every positive shift variance. The §4.3 weight estimates and the §6.3 transfer to general kernels are also formalized. The uniform shifted Gaussian estimate for arbitrary graphs remains open in this project. The entry point in [Solution.lean](Solution.lean) is the implication

```lean
theorem continuous_from_gaussian (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (h : Transverse G L → Holder p → ContinuousGrid.GaussianBound G L) :
    TheoremTwo G L p
```

[Challenge.lean](Challenge.lean) states this implication independently using Mathlib alone. [Targets.lean](Entangled/Targets.lean) defines the full goal. [GeneralKernels.lean](Entangled/GeneralKernels.lean) proves the implication. The branch focuses on Theorem 2. Earlier work on the dyadic theorem and special cases is available in the project history.

## The full goal

Let $G=(V,E)$ be finite, simple and undirected, with no isolated vertices and at least two edges. Order the endpoints of each edge, put $N=|V|$ and write $\mathcal F(x)=\prod_{e=ij}F_e(x_i,x_j)$. Suppose $1<p_e<\infty$, $\sum_e 1/p_e=1$, and the linear forms $L_i$ on $\mathbb R^2$ satisfy $\det(L_i,L_j)\ne0$ on every edge.

For every set $P$ contained in no edge, consider a jointly measurable family of uniformly Schwartz kernels $\varphi_{z,T}$, each with vanishing integral in every coordinate of $P$ separately. For complex $L^{p_e}(\mathbb R^2)$ inputs the desired conclusion is

$$
\int_0^\infty \int_{\mathbb R^2}
\left|\int_{\mathbb R^V} \mathcal F(x) T^{-N}
\varphi_{z,T}((x-Lz)/T)\,dx\right|dz\,\frac{dT}{T}
\le C \prod_e \|F_e\|_{p_e}.
$$

The finite seminorm order is chosen before the seminorm bound. The constant may depend on that bound, the graph, the forms and the exponents. The formal statement uses joint Borel measurability of kernel evaluation.

## Moving weights in §4.3

The [§4.3 guide](blueprints/section43.md) matches the endpoint and derivative bounds to Lean declarations. It gives the constants for the scalar, resolvent and trace-log functionals. The estimates cover the actual Gaussian grid, both orientations of the distinguished edge and the exterior cell.

| Functional | Fixed-scale bounds | Weight derivatives and integrated error |
| --- | --- | --- |
| Scalar | [MoveScalarWindow](Entangled/MoveScalarWindow.lean) | [MoveScalarCone](Entangled/MoveScalarCone.lean) |
| Resolvent | [MovePathWindow](Entangled/MovePathWindow.lean) | [MoveResolventCone](Entangled/MoveResolventCone.lean) and [MovePathIntegral](Entangled/MovePathIntegral.lean) |
| Trace logarithm | [MoveEdgeIntegral](Entangled/MoveEdgeIntegral.lean) | [MoveTraceWindow](Entangled/MoveTraceWindow.lean) and [MoveStarWindow](Entangled/MoveStarWindow.lean) |

## Vertex estimates in §6.2

For every nonempty star at a selected row, let $s_0,s_*$ be the least and greatest prescribed edge areas and $H=\log(4s_*/s_0)$. Integrate against the full reweighted law on any positive finite scale window. The [§6.2 guide](blueprints/section62.md) specifies the measures, constants and normalization.

| Result | Uniform upper bound | Lean source |
| --- | --- | --- |
| Trace-log Hessian for one or two groups, using $S/K$ and $0<\delta\le1/2$ | $C_R(1+\beta)^3\log^2(2/\delta)s_0H^2$ | [PlaneScaleRows.lean](Entangled/PlaneScaleRows.lean) |
| Row square for the original kernels, including $S$ | $C_V(1+\beta)^4s_0H^5$ | [PlaneVertex.lean](Entangled/PlaneVertex.lean) |

Both tests use the normalized cell mask. Their values are half the corresponding quadratic quantities with the raw mask. The full graph normalization is restored in the transfer. The argument covers $\beta>0$, which includes all $\beta>1$ needed for Theorem 2.

## Where to resume

[RealWindows.lean](Entangled/RealWindows.lean) specifies the remaining estimate. The inputs are real tables on equal square meshes, bounded by one and extended by zero. The variable kernel is replaced by a single product of even and odd Gaussians with independent Gaussian shifts. The centre, shifts and scale still range over continuous domains. The bound must be uniform in the window, box size, mesh and support sets.

The [proof guide](blueprints/proof.md) lists the remaining §3 steps. Apply the vertex estimates to nonadjacent pairs and triangles in [WindowGraph.lean](Entangled/WindowGraph.lean), then choose common constants for the Gaussian bound.

## Verification

Run the following from the repository root with the pinned Lean toolchain.

```bash
python3 scripts/check-entrypoints.py
bash scripts/cache.sh
lake build Entangled Challenge Solution
lake env lean Axioms.lean > axioms.log
python3 scripts/audit.py --log axioms.log
bash scripts/verify-comparator.sh comparator.json
```

The last command needs Linux with working Bubblewrap isolation. On a trusted checkout, the optional scripts `bash scripts/replay-section43.sh` and `bash scripts/replay-section62.sh` replay the respective proof exports with all three bundled kernels. The [verification record](docs/verification.md) distinguishes the local trusted-tree replay from the sandboxed workflow. The [AI review](docs/review.md) covers the statement, proof structure and limitations. The [metadata](formalization.yaml) describes a conditional reduction. No claim of an unconditional Palomar formalization is made.

## Attribution

The formalization author is Vjekoslav Kovač. The author credits ChatGPT-6.3 Astra with the paper's mathematical proofs. OpenAI GPT-6 (Codex) wrote the Lean code and documentation and performed the identified AI reviews. See [NOTICE](NOTICE) for software and verification sources. The code is released under [Apache 2.0](LICENSE).
