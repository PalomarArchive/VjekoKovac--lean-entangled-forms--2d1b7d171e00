# AI statement, proof and exposition reviews

These were source reviews by separate OpenAI GPT-6 (Codex) agents, supplemented by the checks in [verification.md](verification.md). No independent human review is claimed. Some reviewers also implemented modules. The scope of each review is given below.

The reference is Vjekoslav Kovač, *Entangled singular integral forms associated with undirected graphs*, manuscript dated 16 December 2026. SHA-256 of `entangled_forms.tex` is `a650391101b3a861d60a1b2f37695ec54c01dae95a7aae7e18970a1869b1438f`.

## Statement fidelity

An AI reviewer who did not write the independent specification compared [Challenge.lean](../Challenge.lean) with manuscript lines 53–75, 190–218, 349–383, 413–425 and 509–518. The final file hash is `2ce0ef82c4a594f6e31a5b6801e7c1a5022a8c98239adba971ea8ef43e25b9cd`.

- Graph finiteness, no loops or parallel unordered edges, no isolated vertices, at least two edges and ordered arguments are present. Selection excludes containment in each individual edge. Only endpoints of an edge must be transverse.
- The full open Hölder range and complex input spaces survive the reduction. The local modulus is outside the inner integral. An undefined Bochner integral cannot contribute a spurious zero because `absIntegral` assigns infinity to nonintegrable inputs.
- The conclusion includes every centre and all positive scales in the outer integrals. Kernels may depend on both parameters with no smooth dependence between them. The finite order precedes the bound, the constant, the selection, the family and the inputs. Joint kernel evaluation uses the Borel measurable structure. An upgrade from completed-Lebesgue-only joint measurability was not proved.
- The estimate on real tables explicitly quantifies over $\beta>1$, all prescribed nonempty supports and all positive finite windows. It uses a factor $2^{-|V|/2}$ from normalizing every mask. The proof of the complex extension restores the normalization and allows another $2^{|E|}$ for the input decomposition.
- The implication contains one extra mathematical premise. Its conclusion has the scope of (1.7). The reduced premise is only the portion of Proposition 3 used in this argument.

The reviewer rechecked the explicit nonemptiness proof, universe and argument binders, and the natural-number casts used to align the independent specification with the solution. Earlier Comparator attempts had detected generated helper-name mismatches. The final replay accepted the reviewed revision.

## Analytic proof

A separate AI reviewer inspected `ShiftForward`, `ShiftSymbol`, `FrequencyLimit` and `SpatialSeries`. The checks included the volume-preserving transport between product and Euclidean coordinates, the sign of the Fourier phase, the factor $2\pi\mathrm i t\xi$ for the odd kernel, the two Gaussian variances, the dilation Jacobian, uniqueness in $L^1$, translation and Fubini. The reviewer implemented `ShiftDecay` and `SymbolPiece`, so the checks of those two modules count as self-review. The mathematical difference from the paper is recorded in [the proof guide](../blueprints/proof.md). The hyperplane division estimates are proved directly on the Fourier side.

## Graph proof and limits of the result

An AI review of `WindowMeasure`, `WindowGraph` and `ShiftReweight` checked the placement of the normalizer, shift density and scale factor, the real mask convention and the identity with the original distinguished kernel. The reviewer also compared the finite-grid and full-input statements. That reviewer's work on `RealShift` was a self-review.

The integrated pair and triangle estimates remain open. In particular, `WindowData.VertexTests` asks for the reweighted integral itself in the triangle branch. The separate exterior summation lemma requires bounds on the measurable unprojected Hessians. The pointwise chain rules hold for fixed weights under their displayed differentiability hypotheses. The quantitative maximal and derivative bounds are inputs to the remaining moving-weight argument. They do not prove the integrated heat estimate.

The proof guide separates these open steps from the unconditional kernel expansion and the checked implication. The project should be described as a reduction until the extra Gaussian premise has been removed.
