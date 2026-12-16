module

public import Entangled.Targets
public import Entangled.Marginal

@[expose] public section

/-! The dyadic single-scale estimate, with the original Lᵖ inputs, and
removal of truncations. The one-scale argument does not require cancellation. -/
noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

omit [DecidableEq V] in
theorem mask_bound (hq : 2 ≤ q) {P : Set V} {σ : Path V q → V → Fin q → ℂ}
    (hs : Signs P σ) (t : Path V q) (x : V → ℝ) : ‖mask σ t x‖ₑ ≤ 1 := by
  rw [← ofReal_norm, mask, norm_prod, ENNReal.ofReal_le_one]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => digitFn_norm_le_one _ (width_pos t hq) hq _ (hs.bound t i) _)

omit [DecidableEq V] in
theorem measurable_mask (σ : Path V q → V → Fin q → ℂ) (t : Path V q) :
    Measurable (mask σ t) :=
  Finset.measurable_fun_prod _ fun i _ =>
    (measurable_digitFn _ _ _).comp (measurable_pi_apply i)

theorem local_dyadic_le (G : Graph V E) (hq : 2 ≤ q) {P : Set V}
    {σ : Path V q → V → Fin q → ℂ} (hs : Signs P σ)
    {p : E → ℝ} {F : E → Plane → ℂ} (hF : Inputs p F square) (t : Path V q) :
    boxCost G σ F t ≤ ∫⁻ x, ‖graphProduct G F x‖ₑ ∂boxMeasure t := by
  have hm : AEStronglyMeasurable (graphProduct G F) (boxMeasure t) := by
    refine Finset.aestronglyMeasurable_fun_prod _ fun e _ => ?_
    exact ((hF e).aemeasurable.comp_quasiMeasurePreserving
      ⟨measurable_edge G e, box_edge_ac G hq t e⟩).aestronglyMeasurable
  apply (absIntegral_le (hm.mul (measurable_mask σ t).aestronglyMeasurable)).trans
  refine lintegral_mono fun x => ?_
  rw [Pi.mul_apply, enorm_mul]
  exact mul_le_of_le_one_right' (mask_bound hq hs t x)

/-- A bound for the product average in every box gives a bound for the
average over any generation, with the transition weights kept outside. -/
theorem average_domination (w : Path V q → Digit V q → ℝ)
    (f : Path V q → ℝ≥0∞) (g : (V → ℝ) → ℝ≥0∞)
    (h : ∀ t, f t ≤ ∫⁻ x, g x ∂boxMeasure t) (n : ℕ) (u : Path V q) :
    average w f n u ≤ ∫⁻ x, g x ∂generation w n u := by
  induction n generalizing u with
  | zero => exact h u
  | succ n ih =>
    rw [average, generation, lintegral_finsetSum_measure]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right (ih _) _

/-- Section 2.1, a single generation with sharp constant one. -/
theorem dyadic_level (G : Graph V E) (hq : 2 ≤ q) (p : E → ℝ) (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (n : ℕ) :
    average w (boxCost G σ F) n [] ≤ normProduct p F square := by
  refine (average_domination w _ _ (local_dyadic_le G hq hs hF) n []).trans ?_
  simpa [graphProduct] using joint_holder (generation w n []) square (edge G)
    (fun _ => 1) (measurable_edge G) (fun e => by rw [one_smul, marginal G hq w hw]) p hp F hF

theorem dyadic_truncation (G : Graph V E) (hq : 2 ≤ q) (p : E → ℝ) (hp : Holder p)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (P : Set V) (σ : Path V q → V → Fin q → ℂ) (hs : Signs P σ)
    (F : E → Plane → ℂ) (hF : Inputs p F square) (N : ℕ) :
    ∑ n ∈ Finset.range N, average w (boxCost G σ F) n [] ≤ N * normProduct p F square := by
  simpa using Finset.sum_le_card_nsmul (Finset.range N) _ _
    (fun n _ => dyadic_level G hq p hp w hw P σ hs F hF n)

/-- Equivalence with **uniform** truncations, retaining all quantifier order. -/
theorem dyadic_iff (G : Graph V E) (q : ℕ) (p : E → ℝ) :
    TheoremOne G q p ↔
    (2 ≤ q → Holder p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ P : Set V, Selected G P →
      ∀ w : Path V q → Digit V q → ℝ, Law G w →
      ∀ σ : Path V q → V → Fin q → ℂ, Signs P σ →
      ∀ F : E → Plane → ℂ, Inputs p F square → ∀ N : ℕ,
        ∑ n ∈ Finset.range N, average w (boxCost G σ F) n [] ≤
          ENNReal.ofReal C * normProduct p F square) := by
  simp only [TheoremOne, dyadic, ENNReal.tsum_eq_iSup_nat, iSup_le_iff]

end Entangled
