module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The odd exponential kernel. Its value at the origin follows the right-hand convention. -/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real

def W (x : ℝ) : ℝ := (if 0 ≤ x then 1 else -1) * (Real.exp (-|x|) / 2)

@[fun_prop]
theorem measurable_W : Measurable W := by
  unfold W
  exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).mul (by fun_prop)

theorem abs_W (x : ℝ) : |W x| = Real.exp (-|x|) / 2 := by
  unfold W
  rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp (-|x|) / 2)]
  split <;> simp

theorem W_le_one (x : ℝ) : |W x| ≤ 1 := by
  rw [abs_W]
  exact (div_le_self (by positivity) (by norm_num)).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))

theorem integrable_exp_abs : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  apply IntegrableOn.union
  · exact (integrableOn_exp_Iic 0).congr_fun
      (fun x hx => by simp [abs_of_nonpos (show x ≤ 0 from hx)]) measurableSet_Iic
  · exact (integrableOn_exp_neg_Ioi 0).congr_fun
      (fun x hx => by simp [abs_of_pos (show 0 < x from hx)]) measurableSet_Ioi

theorem integrable_W : Integrable W := by
  apply (integrable_norm_iff measurable_W.aestronglyMeasurable).mp
  simp_rw [Real.norm_eq_abs, abs_W]
  exact integrable_exp_abs.div_const 2

theorem integrable_W_complex : Integrable (fun x => (W x : ℂ)) :=
  integrable_W.ofReal

theorem memLp_W : MemLp (fun x => (W x : ℂ)) 2 volume := by
  have hm := integrable_W_complex.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine integrable_W.norm.mono' (hm.norm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq]
  exact mul_le_of_le_one_left (abs_nonneg _) (W_le_one x)

end Entangled.Exponential
