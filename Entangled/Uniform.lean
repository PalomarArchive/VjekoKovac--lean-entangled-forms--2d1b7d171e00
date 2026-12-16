module

public import Entangled.Targets

@[expose] public section

/-!
# Uniform expansion inside a box

The transition law on the tree plays no role here. Each of the `q ^ |V|`
children contributes equally to the product average inside its parent.
-/

noncomputable section
namespace Entangled

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

theorem box_split (hq : 2 ≤ q) (t : Path V q) :
    boxMeasure t = ∑ d : Digit V q,
      ENNReal.ofReal ((Fintype.card (Digit V q) : ℝ)⁻¹) • boxMeasure (d :: t) := by
  have hp : ∀ i, IsProbabilityMeasure (cell (base t i) (width t)) :=
    fun i => cell_probability _ (width_pos t hq)
  have hc : ∀ d : Digit V q, ∀ i, IsProbabilityMeasure (cell (base (d :: t) i) (width (d :: t))) :=
    fun d _ => cell_probability _ (width_pos (d :: t) hq)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  apply Measure.pi_eq
  intro s hs
  rw [Measure.finsetSum_apply]
  have hpi (d : Digit V q) : boxMeasure (d :: t) (univ.pi s) =
      ∏ i, cell (base t i + ((d i).val : ℝ) * (width t / q)) (width t / q) (s i) := by
    have := hc d
    exact Measure.pi_pi (fun i => cell (base (d :: t) i) (width (d :: t))) s
  simp only [Measure.smul_apply, smul_eq_mul, hpi]
  rw [← Finset.mul_sum, ← Fintype.prod_sum
    (fun i (k : Fin q) => cell (base t i + (k.val : ℝ) * (width t / q)) (width t / q) (s i))]
  simp_rw [fun i => cell_split (base t i) (width_pos t hq) hq (s i) (hs i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    show Fintype.card (Digit V q) = q ^ Fintype.card V by
      unfold Digit
      rw [Fintype.card_fun, Fintype.card_fin],
    Nat.cast_pow, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hq'.le,
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.pow_ne_top
      (ENNReal.natCast_ne_top q)), one_mul]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

omit [DecidableEq V] in
theorem mask_child (hq : 2 ≤ q) (σ : Path V q → V → Fin q → ℂ)
    (t : Path V q) (d : Digit V q) :
    ∀ᵐ x ∂boxMeasure (d :: t), mask σ t x = ∏ i, σ t i (d i) := by
  let μ := fun i => cell (base (d :: t) i) (width (d :: t))
  have hp : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => cell_probability _ (width_pos (d :: t) hq)
  have hx : ∀ᵐ x ∂boxMeasure (d :: t), ∀ i, x i ∈
      Ico (base (d :: t) i) (base (d :: t) i + width (d :: t)) := by
    apply ae_all_iff.mpr
    intro i
    have hi : ∀ᵐ u ∂μ i, u ∈ Ico (base (d :: t) i) (base (d :: t) i + width (d :: t)) :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ico)
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae hi
  filter_upwards [hx] with x h
  exact Finset.prod_congr rfl fun i _ =>
    digitFn_on_child (base t i) (width_pos t hq) hq (σ t i) (d i) (h i)

/-- The integral of the modulated graph product is a uniform finite sum,
with one constant coefficient per child. -/
theorem integral_mask_split (hq : 2 ≤ q) (σ : Path V q → V → Fin q → ℂ)
    (t : Path V q) (G : Graph V E) (F : E → Plane → ℂ)
    (hi : ∀ d : Digit V q, Integrable (graphProduct G F) (boxMeasure (d :: t))) :
    (∫ x, graphProduct G F x * mask σ t x ∂boxMeasure t) =
      (Fintype.card (Digit V q) : ℝ)⁻¹ • ∑ d : Digit V q,
        (∫ x, graphProduct G F x ∂boxMeasure (d :: t)) * ∏ i, σ t i (d i) := by
  have he (d : Digit V q) :
      (fun x => graphProduct G F x * mask σ t x) =ᵐ[boxMeasure (d :: t)]
        (fun x => graphProduct G F x * ∏ i, σ t i (d i)) := by
    filter_upwards [mask_child hq σ t d] with x hx
    rw [hx]
  rw [box_split hq t, integral_finsetSum_measure, Finset.smul_sum]
  · apply Finset.sum_congr rfl
    intro d _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      integral_congr_ae (he d), integral_mul_const]
  · intro d _
    exact ((hi d).mul_const _ |>.congr (he d).symm).smul_measure ENNReal.ofReal_ne_top

end Entangled
