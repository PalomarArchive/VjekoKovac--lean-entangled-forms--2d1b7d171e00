# Independent AI review of the dyadic graph reduction

A separate Codex AI agent compared `GridCases.lean`, `GridMatrix.lean` and
`GridExterior.lean` with §§2–3 and 5 of Vjekoslav Kovač’s manuscript. I
traced their uses of `AtomPair`, the finite triangle modules, `GridPair`,
`GridReal`, `GridTriangle`, `GridTriangleSum` and `Modes.short_modes`.
I found no missing incidence case in the reduction. **Theorem 1 for general
graphs still depends on three uniform estimates.**

## What the proof establishes

- A real test fixes a smallest-area edge, a largest-area edge,
  $\tau=n_0/(2n_*)$ and $H=\log(2/\tau)$ over the entire tree. The changed
  measures and distinguished kernel $S$ recover the original local form
  with one factor of the normalizer. The signs remain centered for the
  original marginal. The real and imaginary expansions preserve the supports
  and the unit signs off the selected set, at cost at most $2^{|V|+|E|}$.
- The selection condition gives two nonadjacent selected vertices or a
  selected triangle. For a nonadjacent pair the incident edge sets are
  disjoint, even if they have common neighbors. `Atom.pair_estimate` sums each
  star before taking its modulus. It applies $2ab\le a^2+b^2$ with the same
  outer weight for both rows. That weight retains $|S|$ exactly when the
  distinguished edge misses both vertices.
- For a triangle $r,s,t$, the three matrices have orders $(s,r),(s,t),(r,t)$.
  Input arguments retain their original order. Each vertex mass splits into
  two square roots, so zero mass causes no division. The factors
  $|D|^{-2}$ and $|D|^{-3}$ in the pair and triangle sums compensate for
  unused coordinates of the outer assignment on the finite alphabet $D$.
- For an exterior distinguished edge, the split of the outside variables
  separates its endpoints. The two Schur bounds control the marginals of
  $|S|$. The triangle matrices have norm at most one, so truncation at one
  recovers the full form. The spectral sum uses $K=4/\tau^2$ and
  $\delta_j=(2^{-j}/2)^2/K$. I checked $0<\delta_j\le1/2$ and
  $H+\log(2/\delta_j)\le6(H+j)$. The extra factor
  $32\cdot6^k\sum_{j\ge0}(j+1)^k2^{-j}$ is finite and independent of depth.

## What remains

`Grid.theoremOne_of_vertex_tests` assumes a common $A\ge0$ and positive
integer $k$ for every admissible real grid test, uniformly in the supports,
mesh, depth, selection, laws and signs. The estimates below concern every
pair or triangle whose vertices are selected. Each sum uses the path
probabilities and one normalizer per box.

| Premise | Required estimate |
| --- | --- |
| `Rows` | Each ordered nonadjacent pair's weighted squared star sum is at most $A n_0 H^k$. |
| `ExteriorStars` | When the distinguished edge misses the triangle, the normalizer-weighted sum of the six untruncated star Hessians is at most $A n_0(H+\log(2/\delta))^k$ for every $0<\delta\le1/2$. |
| `IncidentMatrices` | When the distinguished edge meets one or two triangle vertices, the summed matrix cost is at most $A n_0 H^k$. |

The incident test takes absolute values **before** summing the exterior
assignments. This is a stronger sufficient bound than taking one modulus
after that sum. The exterior proof works directly on the original cost.
Triangle-free graphs still require the row estimate. The matrix identities
alone do not establish these bounds.

I ran `lake env lean` on a temporary file importing `Entangled.GridExterior`.
I checked both final theorem signatures, printed the three premises and
queried 12 declarations with `#print axioms`, including the final reduction,
pair estimate, matrix identity and exterior bound. Each reported only
`propext`, `Classical.choice` and `Quot.sound`. I did not independently
rederive all underlying spectral estimates or review my own earlier
`Uniform.lean` proof.
