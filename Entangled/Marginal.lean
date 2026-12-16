module

public import Entangled.Boxes

@[expose] public section

/-!
# Projection of a generation onto an edge

The law can change arbitrarily from box to box. The two-digit marginals
suffice for the averaged product measure at *each* depth to project to the
uniform unit square on *every* edge. This is the dyadic calculation in §2.1.
-/

noncomputable section
namespace Entangled

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- Coordinate projection from an arbitrary product of probability measures. -/
theorem pi_projection (μ : V → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i j : V) (hne : i ≠ j) (s t : Set ℝ) :
    Measure.pi μ ((fun x : V → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t)) = μ i s * μ j t := by
  let A (k : V) := if k = i then s else if k = j then t else univ
  have hpi : (fun x : V → ℝ => (x i, x j)) ⁻¹' (s ×ˢ t) = univ.pi A := by
    ext x
    simp only [mem_preimage, mem_prod, mem_pi, mem_univ, forall_const]
    constructor
    · rintro ⟨hi, hj⟩ k
      by_cases hki : k = i
      · simpa [A, hki] using hi
      by_cases hkj : k = j
      · simpa [A, hkj, hne.symm] using hj
      · simp [A, hki, hkj]
    · intro h
      exact ⟨by simpa [A] using h i, by simpa [A, hne.symm] using h j⟩
  have hfactor (k : V) : μ k (A k) =
      (if k = i then μ k s else 1) * (if k = j then μ k t else 1) := by
    by_cases hki : k = i
    · simp [A, hki, hne]
    by_cases hkj : k = j
    · simp [A, hkj, hne.symm]
    · simp [A, hki, hkj]
  rw [hpi, Measure.pi_pi]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  simp

/-- Average a product of two digit functions, using only the two-digit law. -/
theorem pair_average {D : Type*} [Fintype D] (hq : 2 ≤ q)
    (l r : D → Fin q) (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (hpair : ∀ k : Fin q × Fin q, (∑ d, if (l d, r d) = k then p d else 0) = 1 / (q : ℝ)^2)
    (A B : Fin q → ℝ≥0∞) :
    (∑ d, ENNReal.ofReal (p d) * (A (l d) * B (r d))) =
      ((q : ℝ≥0∞)^2)⁻¹ * ((∑ i, A i) * (∑ j, B j)) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he (k : Fin q × Fin q) :
      (∑ d, ENNReal.ofReal (if (l d, r d) = k then p d else 0)) = ((q : ℝ≥0∞)^2)⁻¹ := by
    rw [← ENNReal.ofReal_sum_of_nonneg (by intro d _; split; exact hp d; exact le_rfl),
      hpair, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow hq'.le, ENNReal.ofReal_natCast]
  calc
    _ = ∑ k : Fin q × Fin q,
        (∑ d, ENNReal.ofReal (if (l d, r d) = k then p d else 0)) * (A k.1 * B k.2) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [apply_ite ENNReal.ofReal, ite_mul]
    _ = _ := by
      simp_rw [he, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

/-- At one refinement, averaging the children's independent interval
measures at the endpoints gives the parent product measure. -/
theorem cell_pair_split {D : Type*} [Fintype D] (hq : 2 ≤ q)
    (l r : D → Fin q) (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (hpair : ∀ k : Fin q × Fin q, (∑ d, if (l d, r d) = k then p d else 0) = 1 / (q : ℝ)^2)
    (a b : ℝ) {h : ℝ} (hh : 0 < h) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∑ d, ENNReal.ofReal (p d) *
      (cell (a + ((l d).val : ℝ) * (h / q)) (h / q) s *
       cell (b + ((r d).val : ℝ) * (h / q)) (h / q) t)) = cell a h s * cell b h t := by
  rw [pair_average hq l r p hp hpair
    (fun i => cell (a + (i.val : ℝ) * (h / q)) (h / q) s)
    (fun i => cell (b + (i.val : ℝ) * (h / q)) (h / q) t),
    cell_split a hh hq s hs, cell_split b hh hq t ht, mul_mul_mul_comm (q : ℝ≥0∞),
    ← pow_two, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.pow_ne_top (ENNReal.natCast_ne_top q)),
    one_mul]
  exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))

/-- At each individual box the two endpoints have independent uniform measures. -/
theorem box_edge (G : Graph V E) (hq : 2 ≤ q) (u : Path V q) (e : E) :
    (boxMeasure u).map (edge G e) =
      (cell (base u (G.left e)) (width u)).prod (cell (base u (G.right e)) (width u)) := by
  have hμ : ∀ i, IsProbabilityMeasure (cell (base u i) (width u)) :=
    fun i => cell_probability _ (width_pos u hq)
  refine (Measure.prod_eq ?_).symm
  intro s t hs ht
  rw [Measure.map_apply (measurable_edge G e) (hs.prod ht)]
  exact pi_projection (fun i => cell (base u i) (width u))
    (G.left e) (G.right e) (G.distinct e) s t

/-- The assertion holds below every prefix, including prefixes of probability zero. -/
theorem marginal_below (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (n : ℕ) (u : Path V q) (e : E) :
    (generation w n u).map (edge G e) =
      (cell (base u (G.left e)) (width u)).prod (cell (base u (G.right e)) (width u)) := by
  have h : ∀ v : Path V q, ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t →
      generation w n v (edge G e ⁻¹' (s ×ˢ t)) =
        cell (base v (G.left e)) (width v) s * cell (base v (G.right e)) (width v) t := by
    induction n with
    | zero =>
      intro v s t hs ht
      have := cell_probability (base v (G.right e)) (width_pos v hq)
      rw [generation, ← Measure.map_apply (measurable_edge G e) (hs.prod ht),
        box_edge G hq v e, Measure.prod_prod]
    | succ n ih =>
      intro v s t hs ht
      rw [generation, Measure.finsetSum_apply]
      simp only [Measure.smul_apply, smul_eq_mul, ih _ s t hs ht, base, width]
      exact cell_pair_split (D := Digit V q) hq
        (fun d => d (G.left e)) (fun d => d (G.right e)) (w v) (hw.nonneg v) (hw.pair v e)
        (base v (G.left e)) (base v (G.right e)) (width_pos v hq) hs ht
  have hμ : ∀ i, IsProbabilityMeasure (cell (base u i) (width u)) :=
    fun i => cell_probability _ (width_pos u hq)
  refine (Measure.prod_eq ?_).symm
  intro s t hs ht
  rw [Measure.map_apply (measurable_edge G e) (hs.prod ht)]
  exact h u s t hs ht

/-- The uniform two-dimensional marginal at every generation, including the root. -/
theorem marginal (G : Graph V E) {q : ℕ} (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (n : ℕ) (e : E) :
    (generation w n []).map (edge G e) = square := by
  exact marginal_below G hq w hw n [] e

omit [Fintype V] [DecidableEq V] in
theorem interval_inside_unit (hq : 2 ≤ q) (u : Path V q) (i : V) :
    Ico (base u i) (base u i + width u) ⊆ Ico 0 1 := by
  induction u with
  | nil => simp [base, width]
  | cons d u ih =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hw := width_pos u hq
    have hr : 0 < width u / q := by positivity
    have hd : ((d i).val : ℝ) + 1 ≤ q := by
      exact_mod_cast (show (d i).val + 1 ≤ q from (d i).isLt)
    have hle := mul_le_mul_of_nonneg_right hd hr.le
    rw [add_mul, one_mul, show (q : ℝ) * (width u / q) = width u by field_simp] at hle
    simp only [base, width]
    exact (Ico_subset_Ico (le_add_of_nonneg_right (by positivity))
      (by rw [add_assoc]; exact add_le_add_right hle _)).trans ih

omit [Fintype V] [DecidableEq V] in
theorem cell_ac (hq : 2 ≤ q) (u : Path V q) (i : V) :
    cell (base u i) (width u) ≪ cell 0 1 := by
  rw [cell_unit, cell]
  exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set _ (interval_inside_unit hq u i)))

/-- Even boxes with zero path weight preserve null sets on an edge. -/
theorem box_edge_ac (G : Graph V E) (hq : 2 ≤ q) (u : Path V q) (e : E) :
    (boxMeasure u).map (edge G e) ≪ square := by
  have := cell_probability 0 zero_lt_one
  rw [box_edge G hq u e, square]
  exact (cell_ac hq u (G.left e)).prod (cell_ac hq u (G.right e))

end Entangled
