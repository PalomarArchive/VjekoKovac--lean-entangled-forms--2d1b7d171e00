module

public import Entangled.ScalarProduct
public import Entangled.ScalarLeaf
public import Entangled.PathMatching

@[expose] public section

/-!
# The full dyadic theorem on a matching of arbitrary size

The independent within-box integral splits over the edges. Each selected
endpoint yields cancellation for its own edge. The selection hypothesis
guarantees an active edge outside any given edge. The transition law may
couple all edges, including edges whose endpoints are not selected.
-/

noncomputable section
namespace Entangled
open MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem active_outside (G : Graph V E) (P : Set V) (hP : Selected G P) (i : E) :
    ∃ j, j ≠ i ∧ (G.left j ∈ P ∨ G.right j ∈ P) := by
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp (hP i)
  obtain ⟨j, hj⟩ := G.incident x
  refine ⟨j, ?_, ?_⟩
  · intro h
    subst j
    exact hout (by simpa using hj)
  · rcases hj with rfl | rfl
    · exact .inl hx
    · exact .inr hx

/-- The uniform restricted estimate on any matching, with a single
logarithm of the support ratio. -/
theorem many_restricted [Nonempty E] (G : Graph V E)
    (hd : ∀ i j, i ≠ j → Disjoint ({G.left i,G.right i} : Set V) {G.left j,G.right j})
    (hq : 2 ≤ q) :
    RestrictedDyadic G q (scalarCost (Fintype.card (Digit V q)) + 2) 1 := by
  intro P hP w hw σ hs N S hS hS0 hSfin F hF hZ
  let K := (Fintype.card (Digit V q) : ℝ)
  have hK : 1 ≤ K := by
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    unfold K
    exact_mod_cast (show 1 ≤ Fintype.card (Digit V q) from Fintype.card_pos)
  have hK' := zero_lt_one.trans_le hK
  have : IsProbabilityMeasure square := by
    have := cell_probability 0 zero_lt_one
    unfold square
    infer_instance
  have hL (i : E) : MemLp (F i) 2 square :=
    MemLp.of_bound (F i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hF i))
  let u (i : E) (t : Path V q) := edgeDensity G i (F i) t
  have hu (i : E) (t : Path V q) : ‖mean G i (F i) t‖ ≤ u i t :=
    norm_integral_le_integral_norm _
  have hi (i : E) (t : Path V q) :
      Integrable (fun x ↦ ‖F i (edge G i x)‖) (boxMeasure t) := by
    have := box_probability hq t
    exact (((box_edge_memLp G hq i (hL i) t).comp_of_map
      (measurable_edge G i).aemeasurable).integrable (by norm_num)).norm
  have hu1 (i : E) (t : Path V q) : u i t ≤ 1 := by
    have := box_probability hq t
    have h := integral_mono (hi i t) (integrable_const (1 : ℝ)) (fun x ↦ hF i _)
    simpa [u, edgeDensity] using h
  have hm (r : Path V q → Digit V q → ℝ) (hr : Law G r) (i : E) (t : Path V q) :
      ∑ d, r t d * u i (d :: t) = u i t :=
    conditional_edge G hq r hr i (fun x ↦ ‖F i x‖) (hi i) (hL i).aestronglyMeasurable.norm t
  have hg (e : E) (t : Path V q) (d : Digit V q) : u e (d :: t) ≤ K * u e t := by
    rw [← inv_mul_le_iff₀ hK']
    refine le_trans ?_ (hm _ (uniform_law G hq) e t).le
    exact single_le_sum (f := fun z ↦ K⁻¹ * u e (z :: t))
      (fun z _ ↦ mul_nonneg (inv_nonneg.mpr hK'.le) ((norm_nonneg _).trans (hu e (z :: t))))
      (mem_univ d)
  have hr (i : E) : u i [] ≤ square.real (S i) := by
    unfold u edgeDensity
    rw [← integral_map (measurable_edge G i).aemeasurable
      (box_edge_memLp G hq i (hL i) ([] : Path V q)).aestronglyMeasurable.norm, box_edge G hq]
    change (∫ x, ‖F i x‖ ∂square) ≤ _
    have ht : Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) square :=
      (integrable_indicator_iff (hS i)).mpr (integrableOn_const (measure_ne_top _ _))
    apply le_trans (integral_mono ((hL i).integrable (by norm_num)).norm ht ?_)
    · rw [integral_indicator_const _ (hS i), smul_eq_mul, mul_one]
    · intro x
      by_cases hx : x ∈ S i
      · rw [Set.indicator_of_mem hx]
        exact hF i x
      · simp [Set.indicator_of_notMem hx, hZ i x hx, norm_zero]
  exact scalar_product w hw.nonneg hw.prob (fun i ↦ square.real (S i))
    (fun i ↦ ENNReal.toReal_pos (hS0 i) (hSfin i))
    (fun i ↦ G.left i ∈ P ∨ G.right i ∈ P) (active_outside G P hP)
    u (fun i ↦ mean G i (F i)) (fun i ↦ edgeResponse G σ i (F i))
    (charge G σ (fun i ↦ F i)) hu hu1 hr hK hg (hm w hw)
    (fun i ↦ mean_child_average G hq w hw i (F i) (hL i))
    (fun _ _ ↦ norm_nonneg _)
    (fun i ↦ edgeResponse_le G hq σ hs i (F i) (hL i))
    (fun i hi' ↦ edgeResponse_variance G hq w hw σ hs i hi' (F i) (hL i))
    (fun _ ↦ norm_nonneg _) (fun t ↦ (many_factor G hd hq P σ hs F hF t).le) N

/-- Theorem 1 for every graph with pairwise disjoint edges. -/
theorem dyadic_matching_all (G : Graph V E)
    (hd : ∀ i j, i ≠ j → Disjoint ({G.left i,G.right i} : Set V) {G.left j,G.right j})
    (q : ℕ) (p : E → ℝ) : TheoremOne G q p := by
  have : Nonempty E := Fintype.card_pos_iff.mp (by have := G.many; omega)
  intro hq
  exact dyadic_reduction G q p _ _ (by unfold scalarCost; positivity) zero_lt_one
    (many_restricted G hd hq) hq

end Entangled
