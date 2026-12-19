# AI statement, proof and exposition reviews

These were source reviews by separate OpenAI GPT-6 (Codex) agents, supplemented by the checks in [verification.md](verification.md). No independent human review is claimed. Some reviewers also implemented modules. The scope of each review is given below.

The reference is Vjekoslav Kovač, *Entangled singular integral forms associated with undirected graphs*, manuscript dated 16 December 2026. SHA-256 of `entangled_forms.tex` is `a650391101b3a861d60a1b2f37695ec54c01dae95a7aae7e18970a1869b1438f`.

## Statement fidelity

Several AI reviewers who did not write [Challenge.lean](../Challenge.lean) compared its final SHA-256 `ba994e0a456dd52a05b45f67a3a82149aeb100b531f16a68fe7b85c577a54936` with manuscript lines 53–75 and 190–218. The [elaborated solution statement](../reports/statement.log) gives the Lean definitions.

| Source condition or conclusion | Formalization and review |
| --- | --- |
| Finite simple undirected graph | `Graph` indexes ordered arguments while testing simplicity on unordered endpoint sets. Distinctness excludes loops. Every vertex is incident to an edge and there are at least two edges. |
| Selection | `Selected` means $P$ is contained in no single edge. The choice may vary after the constant. |
| Forms and exponents | `Transverse` tests only the determinants on edges. `Holder` uses real exponents strictly greater than one with reciprocal sum one. |
| Inputs | `Inputs` asks for complex-valued functions in the corresponding $L^p$ spaces for Lebesgue measure. The product uses the stated argument order, without conjugation. |
| Kernels | `AdmissibleAE` takes jointly Lebesgue measurable evaluation on the positive scales. Each kernel is Schwartz, and every seminorm is uniformly bounded. Cancellation holds for each selected coordinate with all others fixed, at every parameter pair. |
| Dependence of constants | `TheoremTwoAE` chooses $d$ before the common seminorm bound $B$, then $C$ before $P$, the family and the edge inputs. `Controlled` requires both indices in the range from zero to $d$. |
| Local and outer integrals | `localForm` uses $T^{-N}$ and $(x-Lz)/T$. The modulus is outside the entire $x$ integral and inside both positive outer integrals. `absIntegral` assigns infinity to nonintegrable inputs. `continuousCost` uses $dz\,dT/T$ over the whole plane and all positive scales. |
| Extra assumptions | The solution proves the required Gaussian estimate. No shift, support, cutoff, finite-window or graph-test premise appears in the main statement. |

Reviewers inspected the common full-measure parameter set in [GraphCompletion](../Entangled/GraphCompletion.lean), its use of continuity on a dense set, zero extension and the two outer measurability lemmas. No pointwise cancellation is lost by selecting a version of the entire kernel. [Parameters](../Entangled/Parameters.lean) also proves inner integrability under the graph hypotheses.

## Analytic proof

A separate AI reviewer inspected `ShiftForward`, `ShiftSymbol`, `FrequencyLimit` and `SpatialSeries`. The checks included the volume-preserving transport between product and Euclidean coordinates, the sign of the Fourier phase, the factor $2\pi\mathrm i t\xi$ for the odd kernel, the two Gaussian variances, the dilation Jacobian, uniqueness in $L^1$, translation and Fubini. The reviewer implemented `ShiftDecay` and `SymbolPiece`, so the checks of those two modules count as self-review. The mathematical difference from the paper is recorded in [the proof guide](../blueprints/proof.md). The hyperplane division estimates are proved directly on the Fourier side.

## Graph proof and limits of the result

An AI review of `WindowMeasure`, `WindowGraph` and `ShiftReweight` checked the placement of the normalizer, shift density and scale factor, the real mask convention and the identity with the original distinguished kernel. The reviewer also compared the finite-grid and full-input statements. That reviewer's work on `RealShift` was a self-review.

The final §3 reviews covered the passage from these local data to the full arbitrary-graph inequality. The [§3 guide](../blueprints/section3.md) records the quantitative changes to the paper's argument.

- A reviewer of the pair reduction checked the injective list of neighbours, probability replacement of omitted coordinates, both orientations of the Schur marginal and the case where the two distinguished endpoints are in opposite blocks. The high-mode estimates use the same integrated row bound.
- A separate reading of the Gram comparison and triangle blocks checked the normal equation for the inverse quadratic form, the use of the Gram bound twice and the factor $M^2$. No lower bound on an individual atom or choice of measurable singular vectors is needed.
- The incidence review checked $S/K$, restoration of exactly one factor of $K$, and the assignment to the first mask or the third side according to the position of the edge. For an internal edge its normalized operator norm is at most $4^8/K$. For one endpoint, the other large side is treated by a separate projected estimate.
- Reviewers checked the six Hessian permutations, the common regularization $2^{-2j-2}/K^3$ and the logarithmic bound $10(H+j)$. The proof uses integrable majorants before Tonelli. The product of the incident threshold and $K$ equals $4^8$, and every cost is absorbed by the same fifth logarithmic power.
- A final independent AI reading compared `GraphWindows`, `GraphBands`, `GraphCharge`, `GraphConclusion`, the public entry point and the metadata with Theorem 2. It checked the maximum over configurations, uniformity in all table and window data and elimination of the Gaussian premise. Review feedback clarified the auxiliary variance range and replaced obsolete references to unfinished graph work.

The manuscript's dyadic theorem and the standalone shift law at zero variance are outside the main claim. The continuous transfer needs only $\beta>1$.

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

The checked conclusions are the positive-variance finite-grid vertex tests. Their subsequent use in the integrated pair and triangle estimates is reviewed above. The standalone Gaussian assertion at zero variance is outside this development. The transfer to Theorem 2 requires only $\beta>1$.
