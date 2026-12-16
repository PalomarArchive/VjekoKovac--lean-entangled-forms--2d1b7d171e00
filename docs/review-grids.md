# Independent AI review of the two grid reductions

A separate Codex AI agent compared the final two entries of the twelve-statement
`Challenge.lean` with §§1.1, 1.2 and 2.1 of Vjekoslav Kovač’s manuscript of
16 December 2026. The reviewed challenge had SHA-256 digest
`a061e2a9e13acbc9b75ae02447cd0f0678a3ee8a5c9e4a884a76e025ee3f1c0a`.

**Finding.** Both statements preserve the full conclusions of the respective
theorems **conditional on uniform restricted estimates**. I found no extra
restriction on the graphs or final inputs beyond the stated conventions.
The tests involve arbitrarily fine meshes. A check at any fixed mesh size
or depth cannot establish their hypotheses.

I wrote none of the grid modules. I contributed `Uniform.lean` and `Kernel.lean`
and treat their splitting and envelope bounds as dependencies. This is an AI
review with no human certification.

## Shared hypotheses and constants

The graph is finite and simple, has at least two edges and no isolated vertices,
and permits either order of the endpoints. The `Nonempty E` instance lets Lean
take the minimum and maximum of the support areas. Its existence follows from
the edge count. Both conclusions retain (1.1)–(1.2), including complex inputs,
the condition that every edge misses a selected vertex, finite $p_e>1$ and
$\sum_e1/p_e=1$.

For each edge, a nonempty finite set $S_e$ of grid labels bounds the support.
A table entry may be any complex number of modulus at most one on this set and
must vanish elsewhere. The table itself may be zero. Write $n_e$ for the area
of the union of the specified cells, $n_0=\min_e n_e$ and $n_*=\max_e n_e$.
Both test estimates require a bound

$$
A n_0\bigl(\log(4 n_*/n_0)\bigr)^C,
\qquad A\ge 0,\quad C>0 .
$$

This is the support factor in (2.1) since $\tau=n_0/(2n_*)$. The continuous
test concerns the original kernels in (1.7). The auxiliary Gaussian shift
parameter $\beta$ of Proposition 3 does not enter this test. Going from that
proposition to the original kernels is a separate task.

## Dyadic tables

In `dyadic_from_grids`, $A,C$ and the estimate `Grid.Restricted` are supplied
for the fixed graph and $q$. The conclusion `TheoremOne` invokes $q\ge2$ and
the Hölder condition. For the first $N$ generations the tests use every
$k\ge N$, with $q^k$ cells per axis of $[0,1)^2$ and $n_e=|S_e|q^{-2k}$.
The case $N=0$ is an empty sum. Otherwise the root is included and the
last parent lies at depth $N-1$. Thus the mesh includes its children.

The test is uniform in the selected set, laws, signs, depth, mesh and tables.
For a parent and a digit vector, `Grid.mass` records each label's probability
under the corresponding normalized **child** interval. The local sum
`Grid.form` uses their product and uniform weight $q^{-|V|}$ on digit vectors.
The potentially correlated transition law in (1.3) enters only through
`level`, after taking the absolute value of each local form. I checked the
definitions against `Grid.local_eq` and the proof of `Grid.reduction` in
`Solution.lean` and its imports. The [dyadic review](review-dyadic-v2.md)
details the interpolation and approximation argument and links a Lean example
that distinguishes the two probability measures.

## Continuous tables

For `continuous_from_grids`, fix the graph, real linear forms and exponents.
After transversality on every edge and the Hölder condition, the hypothesis
requires a single order $d$ and a single logarithmic exponent $C>0$. For
each seminorm cap $B\ge0$, there must be a finite $A\ge0$ uniform over all
admissible selected sets and families satisfying `Controlled φ d B`. This
controls orders $0\le k,j\le d$ in the two seminorm indices. Admissibility
retains joint Borel measurability of evaluation at positive scales, all
uniform Schwartz seminorm bounds and cancellation in each selected
coordinate at every fixed choice of the others.

The test `ContinuousGrid.Tests` quantifies over all $0<a\le b$, all positive
integer radii $n$ and all $k\ge0$. There are $2^k$ cells per axis on
$[-n,n)^2$. The affine change $x\mapsto(x+n)/(2n)$ followed by the floor
label gives physical cell width $2n/2^k$ and $n_e=|S_e|(2n/2^k)^2$. The
indicator in `values` gives zero outside the square, so the clamping in the
label function has no effect there. All edges share this mesh.

Only the inputs are discretized. The test integrates over all centers
$z\in\mathbb R^2$ and scales $T\in(a,b]$ with $dT/T$. It retains the full
kernel family, the factor $T^{-|V|}$ and the modulus after integration in
the vertex variables. Omitting a single endpoint of a finite scale interval
does not affect its integral.

## Continuous proof checks

I read the six `ContinuousGrid` modules and followed their use of
`ContinuousReduction`, `Continuous`, `Parameters` and the interpolation
proof reviewed on the dyadic side.

1. For a fixed scale interval the real multilinear operator takes values in
   complex $L^1(dT\,dz)$ and includes $1/T$ in its value. Its norm is the
   guarded cost. The change $x=Lz+Tv$ accounts for the scaling factor.
   Transversality preserves null sets under the shifted edge projections.
   The proof uses integrability of the slices, so the default value of a
   Bochner integral cannot suppress a divergent term. The logarithmic
   window bound supplies continuity at this step.
2. Zero extension from the box is a linear isometry. The pushforward of
   restricted Lebesgue measure under the label map gives each atom its
   physical area. `table_bound` uses both facts to obtain the restricted
   operator norm estimate. The interpolation constant is chosen before the
   box, finite space and operator. It therefore introduces no dependence
   on $n,k,a,b$.
3. At fixed radius, lower-left corner samples of a Schwartz input converge
   in each finite $L^{p_e}$. The bound for dominated convergence here is
   constant on a finite measure space. Density then extends the inequality
   to all box inputs. This avoids evaluating arbitrary $L^p$ representatives
   at individual corners.
4. Restricting an arbitrary plane input and extending by zero converges to
   the input in $L^{p_e}$ as $n$ increases. This time the majorant for the
   error to the power $p_e$ is the integrable $|F_e|^{p_e}$. The closed
   inequality passes to the limit. The increasing intervals
   $((j+1)^{-1},j+1]$ exhaust the positive scales. The uniform bound loses
   no factor depending on the interval.
5. The final seminorm order is $\max(d,|V|+1)$, accounting for the order
   needed to prove continuity. The constant is $A$ times the interpolation
   constant and precedes the choice of the selected set, kernel and inputs.
   The resulting norms are on the entire plane.

## Lean readback and limits

With Lean 4.35.0 I compiled a fresh copy of the challenge in a separate
directory and compared the output of two temporary files, one importing
`Challenge` and the other importing `Solution`. The two `#check` outputs
agreed for both grid entries. The `#print` comparisons covered the grid
definitions, the restricted cost and the two concluding propositions.
Both modules cast the natural number 2 to a real in the rescaling map and
the cell area formula. This preserves the width $2n/2^k$.
The only difference in this output was the bound type-variable name
in `restrictedCost` (`I` and `E`). The 12 placeholder warnings in the
challenge belong to the specification. I checked the proof dependencies
on the solution side alone.

The readback commands after each import were

```lean
open Entangled MeasureTheory
#print Grid.tag
#print Grid.mass
#print Grid.form
#print Grid.Restricted
#print Grid.project
#print ContinuousGrid.box
#print ContinuousGrid.project
#print ContinuousGrid.values
#print ContinuousGrid.Tests
#print restrictedCost
#print TheoremOne
#print TheoremTwo
#check dyadic_from_grids
#check continuous_from_grids
```

I also compiled four checks on the continuous grid with $n=3$ and $k=2$.
The area of each cell is $9/4$, the origin has zero-based label $(2,2)$,
the lower corner $(-3,-3)$ uses entry $(0,0)$ and the value at $(3,0)$
is zero. Separate `#print axioms` checks on the two solution entries and
ten continuous proof dependencies reported only `propext`, `Classical.choice`
and `Quot.sound`. The two entry reports were

```text
'Entangled.dyadic_from_grids' depends on axioms: [propext, Classical.choice, Quot.sound]
'Entangled.continuous_from_grids' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These checks used the compiled workspace. The project’s Comparator reports
are separate. I did not perform a clean rebuild, audit Mathlib or establish
either general restricted estimate.
