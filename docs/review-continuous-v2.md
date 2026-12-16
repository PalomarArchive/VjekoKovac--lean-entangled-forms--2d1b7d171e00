# Independent AI review of the continuous two-edge estimate

A separate Codex AI agent reviewed the two-edge specification in
`Challenge.lean` and the proofs in the `Green`, `Exponential` and `Leaf` modules
and `ContinuousTwo.lean`. The reviewer wrote none of these modules. The
reviewer contributed to separate results on dyadic estimates, interpolation
and fixed product kernels. This is an AI review without human certification.

## Scope of the result

I compared `continuous_two_general` against Theorem 2 in §1 of the supplied
manuscript, including (1.1), (1.2) and (1.5)–(1.7). The precise specialization
has exactly two edges and exponents $(2,2)$. It covers disjoint edges and
a path, with either ordering of each edge. Every edge map must be invertible.
The two maps may be different. The estimate concerns complex square-integrable
inputs on the full plane and all positive scales. The absolute value stays
inside the center and scale integrals.

The kernel may vary jointly measurably with center and scale, with no product
assumption. The formal measurability condition is joint Borel measurability
of evaluation on the positive-scale domain. The mean-zero condition is
pointwise in the remaining coordinates. The family has uniform bounds for
each Schwartz seminorm, while the estimate itself needs only a finite set
of these bounds. In `leaf_reduction` the order is $N+3$ for $N=|V|$.
The bound is uniform over the selected set, kernel family and inputs once
the graph, forms and common seminorm cap are fixed.

I checked the specialization by compiling a separate Lean example. It
derives the Hölder condition from the two-edge cardinality and instantiates
`continuous_pair_general` with transversality. It expands the conclusion to
the positive-scale integral and ordinary exponent-two `MemLp` and
`eLpNorm` expressions. This checks that the Hölder implication has a
usable premise and that the conclusion uses Lebesgue area on both edges.

## Proof checks

1. **Selection and orientation.** A selected vertex omitted by one edge
   belongs to the other, since there are no isolated vertices. Applying this
   twice produces distinct leaves. Flipping the coordinates of an edge
   preserves area, the full product evaluated on the vertex variables and
   the determinant's nonvanishing. Neither chosen leaf belongs to the other
   edge. This is the exact independence from a variable used in integration
   by parts. The shared endpoint of a path is allowed.
2. **Signs and cancellation.** With the convention $a(x+s)$, convolution
   against $P(s)=e^{-|s|}/2$ has derivative given by convolution against
   $W(s)=\operatorname{sgn}(s)e^{-|s|}/2$ away from the single kernel value
   at zero. Lean takes $W(0)=1/2$, which leaves Lebesgue integrals unchanged.
   Differentiating the two half-line primitives gives $(Pa)'=Wa$ and
   $(Wa)'=Pa-a$. Subtracting the value of the smoothed input at leaf
   coordinate zero is justified by coordinate cancellation before any
   differentiation. The two integrations by parts then have positive signs
   on the derivative terms. The four terms in `Green.expand` use the kernel,
   its two first derivatives and the mixed derivative. The code controls
   integrability with bounded factors times Schwartz functions.
3. **Decay.** Each smoothed difference costs at most one factor of
   $1+\|v\|$. For each of the four kernels, spatial orders $0$ and $N+3$
   and differentiation orders at most two absorb both factors at a cost
   of $4B$ times the common envelope. Thus $16B$ suffices for their sum.
   The envelope $2^{N+1}(1+\|v\|)^{-N-1}$ is integrable in $N$ dimensions.
4. **Fourier normalization.** For $a=2\pi\xi$, adding the two half-line
   Fourier integrals gives $-ia/(1+a^2)$. Reflection in the convolution
   dilation puts the frequency at $-T\xi$. The multiplier norm is bounded
   by both $T|a|$ and $1/(T|a|)$ for nonzero frequency. The two squared
   integrals split at $T=1/|a|$ give at most $1/2$ each for $dT/T$.
   Zero frequency is treated separately. The Plancherel argument checks
   integrability of the convolution and its Fourier transform. Pointwise
   convergence of the local transforms follows from continuous $L^2$
   pairings. Fatou extends the square estimate from Schwartz inputs.
5. **Center integration.** The one-dimensional estimate on almost every
   slice gives the edge estimate. For every fixed shift and $T>0$, changing
   center coordinates contributes $J_e=|\det(L_i,L_j)|^{-1}$. The average
   over the partial shift uses the probability interval $(0,1]$. The sum
   defining the leaf size therefore has squared integral bounded by
   $4J_e\|F_e\|_2^2$. Cauchy–Schwarz for the pair yields the factor
   $4\sqrt{J_eJ_f}$. The shifts of the two edges need no independence.
   Tonelli is applied to the measurable nonnegative majorant. The oriented
   bound uses $64B\sqrt{J_eJ_f}$ times the mass of the common envelope.
6. **Extension and uniformity.** The initial proof assumes bounded continuous
   inputs in $L^2$. The actual truncated operator is continuous into $L^1$
   with the reciprocal scale in the integrand. Equality of costs for
   almost-everywhere equal representatives uses the shifted edge projections.
   The closed inequality passes through the dense product of Schwartz
   inputs with its uniform constant intact. Exhaustion removes the window,
   and finiteness of the set of selections gives a common constant. The
   logarithmic window bound supplies continuity only. There is no logarithmic
   loss in the final estimate.

## Verification and limits

I found no missing analytic hypothesis or mismatch in this specialization.
The argument uses a scalar Green function and Plancherel, an alternative
to the paper's general Gaussian and matrix argument. It does not settle
other continuous exponent pairs or graphs with more than two edges.

During review I ran `lake build Entangled.LeafReduction Entangled.GreenDecay Entangled.GreenLocal Entangled.LeafTonelli`
and used `lake env lean` for the separate example and axiom checks.
The checked declarations included `Green.expand`, `Green.dominated`,
`Green.decay`, `Exponential.square_bound`, `Exponential.leafSize_pair`,
`Exponential.leaf_tonelli`, `LeafBound.extend`, `leaf_reduction`,
`leaf_bound` and `continuous_pair_general`. Each axiom report listed only
`propext`, `Classical.choice` and `Quot.sound`. I did not independently
audit mathlib or run Comparator. The release reports document the separate
project-level checks.
