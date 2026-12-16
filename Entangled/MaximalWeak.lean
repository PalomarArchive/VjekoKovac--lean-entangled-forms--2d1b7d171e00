module

public import Entangled.MaximalSize

/-!
# Weak estimates on the actual dyadic chains

The weak (1,1) and logarithmic weak estimates of §5 are proved directly
for the maxima used at the boxes. Stopping at the first crossing of a
threshold recovers the first bound. For the second, the sum of the two
one-dimensional compensators bounds the expected cost of stopping.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ L : ℝ} {i j : V}

/-- Stop the row average at the first threshold crossing. -/
private def stopRow (u : Plane → ℝ) (i j : V) (τ L : ℝ) (s t : Path V q) : ℝ :=
  ∫ z : Plane, if L < W u j τ s z.1 then L else u z ∂(I i t).prod (I j t)

private theorem stop_int (hq : 2 ≤ q) (hu : UnitBound u) (i j : V) (τ L : ℝ)
    (s t : Path V q) :
    Integrable (fun z : Plane => if L < W u j τ s z.1 then L else u z)
      ((I i t).prod (I j t)) := by
  have := prob hq i t
  have := prob hq j t
  have hm : MeasurableSet {z : Plane | L < W u j τ s z.1} :=
    measurableSet_lt measurable_const ((W_meas hq hu j τ s).comp measurable_fst)
  let hdec : DecidablePred (fun z : Plane => z ∈ {y : Plane | L < W u j τ s y.1}) :=
    fun z => inferInstanceAs (Decidable (L < W u j τ s z.1))
  exact @Integrable.piecewise _ _ _ _ _ _ _ _ _ hdec hm.nullMeasurableSet (integrable_const L).integrableOn
    (hu.integrable _).integrableOn

private theorem stop_row_int (hq : 2 ≤ q) (hu : UnitBound u) (i j : V) (τ L : ℝ)
    (s t : Path V q) :
    Integrable (fun x => if L < W u j τ s x then L else row u j t x) (I i t) := by
  have := prob hq i t
  have hm : MeasurableSet {x | L < W u j τ s x} :=
    measurableSet_lt measurable_const (W_meas hq hu j τ s)
  let hdec : DecidablePred (fun z => z ∈ {y | L < W u j τ s y}) :=
    fun z => inferInstanceAs (Decidable (L < W u j τ s z))
  exact @Integrable.piecewise _ _ _ _ _ _ _ _ _ hdec hm.nullMeasurableSet (integrable_const L).integrableOn
    (row_int hq hu i j t).integrableOn

private theorem stop_formula (hq : 2 ≤ q) (hu : UnitBound u) (i j : V) (τ L : ℝ)
    (s t : Path V q) : stopRow u i j τ L s t =
      ∫ x, if L < W u j τ s x then L else row u j t x ∂I i t := by
  have := prob hq i t
  have := prob hq j t
  rw [stopRow, integral_prod _ (stop_int hq hu i j τ L s t)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    by_cases h : L < W u j τ s x <;> simp [h, row])

private theorem stop_change (hq : 2 ≤ q) (hu : UnitBound u)
    (i j : V) (τ L : ℝ) (t : Path V q) (d : Digit V q) :
    stopRow u i j τ L (d::t) (d::t) ≤ stopRow u i j τ L t (d::t) := by
  rw [stop_formula hq hu, stop_formula hq hu]
  refine integral_mono (stop_row_int hq hu _ _ _ _ _ _) (stop_row_int hq hu _ _ _ _ _ _) ?_
  intro x
  by_cases h : L < W u j τ t x
  · simp [h, h.trans_le (W_mono _ _ _ _ d x)]
  · simp only [ite_eq_right h]
    split
    · next hx =>
        rw [W] at hx
        exact ((lt_max_iff.mp hx).resolve_left h).le
    · exact le_rfl

private theorem stop_initial (hq : 2 ≤ q) (hu : UnitBound u)
    (i j : V) (hl : τ/2 ≤ L) :
    stopRow u i j τ L ([] : Path V q) [] ≤ ∫ z, u z ∂square := by
  let t : Path V q := []
  have := prob hq i t
  have := prob hq j t
  have := cell_probability 0 zero_lt_one
  have he : (∫ z, u z ∂square) = ∫ x, row u j t x ∂I i t :=
    integral_prod _ (hu.integrable ((I i t).prod (I j t)))
  rw [stop_formula hq hu, he]
  refine integral_mono (stop_row_int hq hu _ _ _ _ _ _) (row_int hq hu i j t) fun x => ?_
  split
  · next hx =>
      rw [W] at hx
      exact ((lt_max_iff.mp hx).resolve_left (not_lt.mpr hl)).le
  · exact le_rfl

theorem W_cutoff_mono (u : Plane → ℝ) (j : V) (hl : τ ≤ L) (t : Path V q) (x : ℝ) :
    W u j τ t x ≤ W u j L t x := by
  induction t with
  | nil => rw [W, W]; exact max_le_max (by linarith) le_rfl
  | cons d t ih => rw [W, W]; exact max_le_max ih le_rfl

theorem m_cutoff_mono (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hl : τ ≤ L) (hs : L ≤ 1)
    (i j : V) (t : Path V q) : m u i j τ t ≤ m u i j L t := by
  have h (s : Path V q) : localMax u i j τ s ≤ localMax u i j L s := by
    simp only [localMax, J, sub_add_cancel]
    exact max_le_max (integral_mono (W_int hq hu ht (hl.trans hs) i j s s)
      (W_int hq hu (ht.trans_le hl) hs i j s s) (W_cutoff_mono _ _ hl s))
      (integral_mono (W_int hq hu.swap ht (hl.trans hs) j i s s)
      (W_int hq hu.swap (ht.trans_le hl) hs j i s s) (W_cutoff_mono _ _ hl s))
  induction t with
  | nil => rw [m, m]; exact max_le_max hl (h _)
  | cons d t ih => rw [m, m]; exact max_le_max ih (h _)

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {p : Path V q → Digit V q → ℝ}

/-- The integrated weak (1,1) inequality on paths of every depth. -/
theorem row_weak (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (hl : τ/2 ≤ L) (n : ℕ) :
    L * level p n [] (fun t => (I i t).real {x | L < W u j τ t x}) ≤ ∫ z, u z ∂square := by
  let f (t : Path V q) := stopRow u i j τ L t t
  rw [← level_mul]
  calc
    _ ≤ level p n [] f := by
      refine level_mono hp.nonneg n [] fun t _ => ?_
      have := prob hq i t
      have hm : MeasurableSet {x | L < W u j τ t x} :=
        measurableSet_lt measurable_const (W_meas hq hu j τ t)
      dsimp only [f]
      rw [stop_formula hq hu]
      refine le_trans ?_ (integral_mono ((integrable_const L).indicator hm)
        (stop_row_int hq hu i j τ L t t) (fun x => ?_))
      · rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]
      · by_cases h : L < W u j τ t x <;> simp [h, row_nonneg hu j t x]
    _ ≤ f [] := by
      apply expect_le_initial _ hp.nonneg
      intro t
      exact (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (stop_change hq hu i j τ L t d) (hp.nonneg _ _)).trans_eq
        (conditional_pair hq hp hij t _ (stop_int hq hu i j τ L t))
    _ ≤ _ := stop_initial hq hu i j hl

/-- Weak estimate with one logarithm for the second maximum. The cutoff
is raised to the threshold before stopping, avoiding a loss of log(1/τ)
when the threshold is much larger than τ. -/
theorem normalizer_weak (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hl : τ ≤ L) (hs : L ≤ 1) (n : ℕ) :
    L * level p n [] (fun t => if L < m u i j τ t then 1 else 0) ≤
      4 * (1 + log (2 / L)) * ∫ z, u z ∂square := by
  have hL := ht.trans_le hl
  let f (t : Path V q) := if L < m u i j L t then L/2 else D u i j L t
  have hcross (t : Path V q) (h : L < localMax u i j L t) : L/2 ≤ D u i j L t := by
    apply le_trans _ (A_le_D hq hu hL hs i j t)
    linarith only [h, localMax_le hq hu hL hs i j t]
  have hstep (t : Path V q) : (∑ d, p t d * f (d::t)) ≤ f t := by
    by_cases h : L < m u i j L t
    · have h' (d : Digit V q) : L < m u i j L (d::t) := h.trans_le (m_mono _ _ _ _ _ _)
      simp only [f, ite_eq_left h, ite_eq_left (h' _), ← Finset.sum_mul, hp.prob, one_mul, le_refl]
    · rw [show f t = D u i j L t by simp [f,h]]
      refine le_trans (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg t d))
        (D_step hq hp hij hu hL hs t)
      unfold f
      split
      · next hc =>
          rw [m] at hc
          exact hcross _ ((lt_max_iff.mp hc).resolve_left h)
      · exact le_rfl
  have hinit : f [] ≤ D u i j L ([] : Path V q) := by
    unfold f
    split
    · next hc =>
        rw [m] at hc
        exact hcross _ ((lt_max_iff.mp hc).resolve_left (lt_irrefl _))
    · exact le_rfl
  rw [← level_mul]
  calc
    _ ≤ level p n [] (fun t => 2 * f t) := by
      refine level_mono hp.nonneg n [] fun t _ => ?_
      have hd := (A_nonneg hq hu hL hs i j t).trans (A_le_D hq hu hL hs i j t)
      unfold f
      split
      · next h =>
          rw [ite_eq_left (h.trans_le (m_cutoff_mono hq hu ht hl hs i j t))]
          linarith
      · split <;> linarith
    _ ≤ 2 * (2 * (1 + log (2 / L)) * ∫ z, u z ∂square) := by
      rw [level_mul]
      exact mul_le_mul_of_nonneg_left ((expect_le_initial p hp.nonneg f hstep n).trans
        (hinit.trans (D_initial hq hu hL hs i j))) (by norm_num)
    _ = _ := by ring

end Entangled.Maximal
