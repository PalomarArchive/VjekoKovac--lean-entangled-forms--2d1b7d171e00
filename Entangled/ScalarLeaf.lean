module

public import Entangled.Matching

@[expose] public section

/-!
# Single-edge responses for a matching

The modulated integral is bounded by the conditional L¹ mean. A selected
endpoint also gives a bound by the standard deviation of the child means.
-/

noncomputable section
namespace Entangled
open MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

def edgeDensity (G : Graph V E) (i : E) (F : Plane → ℂ) (t : Path V q) : ℝ :=
  ∫ x, ‖F (edge G i x)‖ ∂boxMeasure t

def edgeResponse (G : Graph V E) (σ : Path V q → V → Fin q → ℂ)
    (i : E) (F : Plane → ℂ) (t : Path V q) : ℝ :=
  ‖∫ x, F (edge G i x) *
    (digitFn (base t (G.left i)) (width t) (σ t (G.left i)) (x (G.left i)) *
     digitFn (base t (G.right i)) (width t) (σ t (G.right i)) (x (G.right i))) ∂boxMeasure t‖

theorem edgeResponse_le (G : Graph V E) (hq : 2 ≤ q) {P : Set V}
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (i : E) (F : Plane → ℂ) (hF : MemLp F 2 square) (t : Path V q) :
    edgeResponse G σ i F t ≤ edgeDensity G i F t := by
  have := box_probability hq t
  have h := (((box_edge_memLp G hq i hF t).comp_of_map
    (measurable_edge G i).aemeasurable).integrable (by norm_num)).norm
  refine norm_integral_le_of_norm_le h (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul]
  have hb (j : V) : ‖digitFn (base t j) (width t) (σ t j) (x j)‖ ≤ 1 :=
    digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t j) _
  exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left
    (norm_nonneg _) (hb _)).trans (hb _))

omit [DecidableEq V] in
private theorem scalar_digit {t : Path V q} (hq : 2 ≤ q) (j : V)
    (σ : Path V q → V → Fin q → ℂ) (d : Digit V q) :
    ∀ᵐ x ∂boxMeasure (d :: t),
    digitFn (base t j) (width t) (σ t j) (x j) = σ t j (d j) := by
  let μ := fun i ↦ cell (base (d :: t) i) (width (d :: t))
  have hp : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ cell_probability _ (width_pos (d :: t) hq)
  have hi : ∀ᵐ y ∂μ j, y ∈ Set.Ico (base (d :: t) j) (base (d :: t) j + width (d :: t)) :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ico)
  filter_upwards [(measurePreserving_eval μ j).quasiMeasurePreserving.ae hi] with x hx
  exact digitFn_on_child _ (width_pos t hq) hq _ (d j) hx

private theorem response_split (G : Graph V E) (hq : 2 ≤ q)
    (σ : Path V q → V → Fin q → ℂ) (i : E) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (t : Path V q) :
    edgeResponse G σ i F t = ‖∑ d : Digit V q, (Fintype.card (Digit V q) : ℝ)⁻¹ •
      (mean G i F (d :: t) * (σ t (G.left i) (d (G.left i)) *
        σ t (G.right i) (d (G.right i))))‖ := by
  let b (d : Digit V q) := σ t (G.left i) (d (G.left i)) * σ t (G.right i) (d (G.right i))
  have hi (d : Digit V q) : Integrable (fun x ↦ F (edge G i x)) (boxMeasure (d :: t)) := by
    have := box_probability hq (d :: t)
    exact ((box_edge_memLp G hq i hF _).comp_of_map
      (measurable_edge G i).aemeasurable).integrable (by norm_num)
  have he (d : Digit V q) :
      (fun x ↦ F (edge G i x) * (digitFn (base t (G.left i)) (width t) (σ t (G.left i))
        (x (G.left i)) * digitFn (base t (G.right i)) (width t) (σ t (G.right i))
        (x (G.right i)))) =ᵐ[boxMeasure (d :: t)] (fun x ↦ F (edge G i x) * b d) := by
    filter_upwards [scalar_digit (t := t) hq (G.left i) σ d,
      scalar_digit (t := t) hq (G.right i) σ d] with x hl hr
    rw [hl, hr]
  rw [edgeResponse, box_split hq t, integral_finsetSum_measure]
  · congr 1
    apply sum_congr rfl
    intro d _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_congr_ae (he d), integral_mul_const]
    rfl
  · intro d _
    exact (((hi d).mul_const _).congr (he d).symm).smul_measure ENNReal.ofReal_ne_top

private theorem weighted_cancel (G : Graph V E) (hq : 2 ≤ q) {P : Set V}
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ) (i : E)
    (hi : G.left i ∈ P ∨ G.right i ∈ P) (t : Path V q) :
    ∑ d : Digit V q, (Fintype.card (Digit V q) : ℝ)⁻¹ •
      (σ t (G.left i) (d (G.left i)) * σ t (G.right i) (d (G.right i))) = 0 := by
  let π (d : Digit V q) := (d (G.left i), d (G.right i))
  let b (z : Fin q × Fin q) := σ t (G.left i) z.1 * σ t (G.right i) z.2
  calc
    _ = ∑ z : Fin q × Fin q,
        (∑ d, if π d = z then (Fintype.card (Digit V q) : ℝ)⁻¹ else 0) • b z := by
      simp_rw [Finset.sum_smul]
      rw [sum_comm]
      simp [ite_smul, b, π]
    _ = 0 := by
      have hw (z : Fin q × Fin q) :
          (∑ d, if π d = z then (Fintype.card (Digit V q) : ℝ)⁻¹ else 0) = 1 / (q : ℝ)^2 :=
        (uniform_law G hq).pair t i z
      simp_rw [hw, ← Finset.smul_sum, Fintype.sum_prod_type, b, ← Finset.mul_sum,
        ← Finset.sum_mul]
      rcases hi with h|h <;> simp [hs.cancel t _ h]

private theorem weighted_CS {D : Type*} [Fintype D]
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (hp : ∑ d, w d = 1)
    (a b : D → ℂ) (A : ℂ) (hb : ∀ d, ‖b d‖ ≤ 1) (hz : ∑ d, w d • b d = 0) :
    ‖∑ d, w d • (a d * b d)‖ ^ 2 ≤ ∑ d, w d * ‖a d - A‖^2 := by
  have he : ∑ d, w d • ((a d - A) * b d) = ∑ d, w d • (a d * b d) := by
    simp_rw [sub_mul, smul_sub, ← mul_smul_comm _ A, sum_sub_distrib, ← mul_sum, hz, mul_zero,
      sub_zero]
  rw [← he]
  have hbound : ‖∑ d, w d • ((a d - A) * b d)‖ ≤ ∑ d, w d * ‖a d - A‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (hw d), norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hb d)) (hw d)
  apply (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans
  apply le_trans _ (show (∑ d, w d * ‖a d - A‖^2) * (∑ d, w d) ≤ _ by rw [hp, mul_one])
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun d _ ↦ mul_nonneg (hw d) (sq_nonneg _))
    (fun d _ ↦ hw d) (fun d _ ↦ le_of_eq (by ring))

/-- A selected endpoint suffices. The two endpoints can both be selected. -/
theorem edgeResponse_variance (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) {P : Set V}
    (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ) (i : E)
    (hi : G.left i ∈ P ∨ G.right i ∈ P) (F : Plane → ℂ) (hF : MemLp F 2 square)
    (t : Path V q) :
    edgeResponse G σ i F t ^ 2 ≤ ∑ d, w t d * ‖mean G i F (d :: t) - mean G i F t‖^2 := by
  rw [response_split G hq σ i F hF t, variance_uniform G hq w hw i F hF t]
  apply weighted_CS _ ((uniform_law G hq).nonneg t) ((uniform_law G hq).prob t)
    (fun d ↦ mean G i F (d :: t)) _ (mean G i F t) _ (weighted_cancel G hq σ hs i hi t)
  intro d
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs.bound t _ _)).trans (hs.bound t _ _)

end Entangled
