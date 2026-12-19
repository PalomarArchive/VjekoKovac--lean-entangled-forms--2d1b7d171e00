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

The integrated pair and triangle estimates remain open. In particular, `WindowData.VertexTests` asks for the reweighted integral itself in the triangle branch. The separate exterior summation lemma requires bounds on the measurable unprojected Hessians. The pointwise chain rules hold for fixed weights under their displayed differentiability hypotheses. The quantitative weight estimates now cover the three continuous functionals. The new §6.2 results supply the individual measurable vertex estimates. The graph configurations still require their own finite reindexing and summation proofs.

The proof guide separates these open steps from the unconditional kernel expansion and the checked implication. The project should be described as a reduction until the extra Gaussian premise has been removed.

## Independent AI review of the §4.3 additions

The review used lines 1154–1316 of the manuscript and the absorption step near lines 1625–1639, restricted to the continuous Gaussian grid. The [detailed guide](../blueprints/section43.md) gives the domains, constants and changes of coordinates.

- The agent who developed the trace-log motion estimates separately reviewed the scalar, trace differentiation, edge and path estimates. The scalar counts are two row occurrences and one column occurrence. The scale null set is independent of the shift. A dimension-dependent majorant in the trace differentiation proof is used only to justify an identity.
- An early resolvent calculation established estimates in fixed coordinates. Review identified the need for local equality with the actual changing energy. The later review of `MoveResolventChange`, `MovePathEntries` and `MoveResolventCone` confirmed the identities in nested neighbourhoods of the two zero parameters, the two orientations and the graph condition on the auxiliary arms.
- The trace differentiation agent reviewed the six `MoveLog` modules and the localized Hessian and speed estimates. The endpoint agent independently checked the weights, product axes, Gaussian slices and exceptional factor. A marked edge receives exactly one factor of $1/K$. The selected insertion is a distinct choice, with value zero in a block missing the vertex.
- A separate read of the grid, absorption and integrated error modules and the §4.3 guide checked constants, the position of the supremum, and all four concrete row and column identifications. It confirmed the distinction between the raw mixed-motion estimate and the nonnegative residual after half the diagonal Hessian is absorbed. The stated neighbourhoods in the guide were clarified after this review.

These are AI source reviews by contributors working on different modules. No reviewer is counted as independent for their own code. The §6.2 checks are described separately below.

## Independent AI review of the §6.2 additions

The source locations are the two star tests of §2.3 and lines 1538–1713 of the manuscript. The [§6.2 guide](../blueprints/section62.md) gives the formulas and links. Reviewers checked modules outside their own implementation assignments.

- The integration and coefficient reviewers checked the differentiated observables and cancellation against the fixed-weight identities. With $y=tu$ the spatial derivative of the shift density along $-\beta e_i$ contributes $+u_i\rho_\beta$. The energy endpoint at the upper time is subtracted. Only first derivatives of cone weights enter.
- The regularity reviewer checked the change of variables, signed flux and row transfer. The Jacobian is $t^{|V|}$. Changing the row variance multiplies the Gram comparison bound by $\sqrt2$. For the raw mask the Hessian comparison factor is two. Normalizing the mask cancels this factor. The scalar square is $Q_{rr}/4$ at the switched variance.
- The resolvent reviewer checked the scalar and trace-log estimates, including the two-block column assignment. Every auxiliary charge uses the same normalizer, masses and variances. Disjoint blocks cannot share a double insertion. Two orders of a mixed pair give the paper's symmetric coefficient.
- The column reviewer checked the resolvent estimates, including the compact inverse bound, retention of the edge decay in both derivatives, both orientations and the empty ordinary product. The remainder uses $S/K$ and $\delta K^4\le1$. The row estimate before interpolation loses only one inverse power of $\lambda$.
- A separate final reading of the eight modules giving the row, interpolation and finite-sum conclusions checked the quantifiers for the partition, the original $S$ in the second test and the product of masses. Distinct incident edges have distinct neighbours by simplicity. The reviewer found no missing factor. The guide spells out the mask normalization, the factor carried by the graph measure and the restriction to positive shift variance.
- An additional AI reviewer read the new window measurability and real-integral modules and the §6.2 guide against the paper. The review confirmed the use of the original law, the two partition cases of the first estimate, and the conversion to real integrals.

The checked conclusions are the positive-variance finite-grid vertex tests. They leave the integrated pair and triangle estimates open. The standalone Gaussian assertion at zero variance is outside this development. The transfer to Theorem 2 requires only $\beta>1$.
