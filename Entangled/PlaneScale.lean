module

public import Entangled.PlaneDensity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian scaling and first moments for §6.2

The substitution y = t • u fixes the variance at β. The time derivative of
the centre now contributes uᵢ. Its absolute moment is the same quantity
estimated for the derivative of the Gaussian shift in `Heat`.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Real Finset
open scoped ENNReal

variable {V : Type} [Fintype V] {β t : ℝ}

theorem shiftDensity_pos (hβ : 0 < β) (u : V → ℝ) : 0 < shiftDensity β u :=
  prod_pos fun _ _ => Heat.g_pos hβ _

theorem shiftDensity_measurable (β : ℝ) : Measurable (shiftDensity (V := V) β) := by
  unfold shiftDensity Heat.g
  fun_prop

theorem shiftDensity_integrable (hβ : 0 < β) : Integrable (shiftDensity (V := V) β) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => Heat.g β)
    fun _ => Heat.g_integrable hβ

theorem shiftDensity_mass (hβ : 0 < β) : (∫ u : V → ℝ, shiftDensity β u) = 1 := by
  unfold shiftDensity
  rw [integral_fintype_prod_volume_eq_prod (fun _ : V => Heat.g β)]
  exact prod_eq_one fun _ _ => Heat.g_mass hβ

theorem shiftDensity_lintegral (hβ : 0 < β) :
    (∫⁻ u : V → ℝ, ENNReal.ofReal (shiftDensity β u)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (shiftDensity_integrable hβ)
    (ae_of_all _ fun u => (shiftDensity_pos hβ u).le), shiftDensity_mass hβ, ENNReal.ofReal_one]

theorem shiftDensity_moment (hβ : 0 < β) (i : V) :
    Integrable (fun u : V → ℝ => |u i| * shiftDensity β u) ∧
    (∫ u : V → ℝ, |u i| * shiftDensity β u) ≤ √β * √2 := by
  classical
  let D := fun u : V → ℝ =>
    β * 1 * deriv (fun s => Heat.density β 1 (Function.update u i s)) (u i)
  have he (u : V → ℝ) : |u i| * shiftDensity β u = |D u| := by
    have hh : D u = -u i * shiftDensity β u := by
      unfold D shiftDensity
      simp only [Heat.density_slice_deriv hβ zero_lt_one, one_pow, mul_one,
        (Heat.g_spatial hβ (u i)).deriv]
      rw [← prod_erase_mul _ _ (mem_univ i)]
      field_simp
    rw [hh, abs_mul, abs_neg, abs_of_pos (shiftDensity_pos hβ _)]
  obtain ⟨hi,hb⟩ := Heat.density_derivative_L1 hβ zero_lt_one i
  simp_rw [he]
  exact ⟨hi.abs,hb⟩

/-- A common envelope for the scale and all shift velocities. -/
def shiftForce (u : V → ℝ) := 1 + ∑ i, |u i|

theorem shiftForce_nonneg (u : V → ℝ) : 0 ≤ shiftForce u :=
  add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)

theorem shiftForce_integral (hβ : 0 < β) :
    Integrable (fun u : V → ℝ => shiftForce u * shiftDensity β u) ∧
    (∫ u : V → ℝ, shiftForce u * shiftDensity β u) ≤
      1 + Fintype.card V * (√β * √2) := by
  have hi (i : V) (_ : i ∈ univ) := (shiftDensity_moment hβ i).1
  simp_rw [shiftForce, add_mul, one_mul, sum_mul]
  have h₀ := shiftDensity_integrable (V := V) hβ
  refine ⟨h₀.add (integrable_finsetSum _ hi), ?_⟩
  rw [integral_add h₀ (integrable_finsetSum _ hi), integral_finsetSum _ hi, shiftDensity_mass hβ]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (add_le_add_right (sum_le_sum (s := univ) fun i _ => (shiftDensity_moment hβ (i : V)).2) 1)

theorem shiftForce_lintegral (hβ : 0 < β) :
    (∫⁻ u : V → ℝ, ENNReal.ofReal (shiftForce u * shiftDensity β u)) ≤
      ENNReal.ofReal (1 + Fintype.card V * (√β * √2)) := by
  obtain ⟨hi,hb⟩ := shiftForce_integral (V := V) hβ
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u =>
    mul_nonneg (shiftForce_nonneg u) (shiftDensity_pos hβ u).le)]
  exact ENNReal.ofReal_le_ofReal hb

theorem shiftForce_cost (hβ : 0 < β) :
    1 + Fintype.card V * (√β * √2) ≤ (1 + Fintype.card V) * (1 + β) := by
  have h : √β * √2 ≤ 1 + β := by
    nlinarith [sq_sqrt hβ.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_nonneg (√β - √2)]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

private theorem g_scale (hβ : 0 < β) (ht : 0 < t) (x : ℝ) :
    Heat.g (β*t^2) (t*x) = t⁻¹ * Heat.g β x := by
  have hs : √(2 * π * (β * t^2)) = √(2 * π * β) * t := by
    rw [← mul_assoc, sqrt_mul (by positivity), sqrt_sq ht.le]
  have he : -((t * x)^2) / (2 * (β * t^2)) = -(x^2) / (2 * β) := by field_simp
  unfold Heat.g
  rw [hs, he]
  ring

theorem density_scale (hβ : 0 < β) (ht : 0 < t) (u : V → ℝ) :
    Heat.density β t (t • u) = (t ^ Fintype.card V)⁻¹ * shiftDensity β u := by
  simp only [Heat.density, Pi.smul_apply, smul_eq_mul, g_scale hβ ht, shiftDensity,
    prod_mul_distrib, prod_const, card_univ, inv_pow]

theorem integral_density_scale (hβ : 0 < β) (ht : 0 < t) (f : (V → ℝ) → ℝ) :
    (∫ y, f y * Heat.density β t y) =
      ∫ u, f (t • u) * shiftDensity β u := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun y => f y * Heat.density β t y) t (hR := ht.le)
  simp only [Module.finrank_pi, smul_eq_mul, density_scale hβ ht,
    mul_left_comm _ ((t ^ Fintype.card V)⁻¹), integral_const_mul] at h
  exact (mul_left_cancel₀ (by positivity : (t ^ Fintype.card V)⁻¹ ≠ 0) h).symm

theorem lintegral_density_scale (hβ : 0 < β) (ht : 0 < t) (f : (V → ℝ) → ℝ≥0∞) :
    (∫⁻ y, f y * ENNReal.ofReal (Heat.density β t y)) =
      ∫⁻ u, f (t • u) * ENNReal.ofReal (shiftDensity β u) := by
  let c := (t ^ Fintype.card V)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let g y := f y * ENNReal.ofReal (Heat.density β t y)
  have h : (∫⁻ u, g (t • u)) = ENNReal.ofReal c * ∫⁻ y, g y := by
    calc
      _ = ∫⁻ y, g y ∂Measure.map (fun x => t • x) volume :=
        (lintegral_map_equiv g
          (Homeomorph.smul (isUnit_iff_ne_zero.mpr ht.ne').unit).toMeasurableEquiv).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure, smul_eq_mul,
          Module.finrank_pi, abs_of_pos hc]
  have h' : (∫⁻ u, g (t • u)) =
      ENNReal.ofReal c * ∫⁻ u, f (t • u) * ENNReal.ofReal (shiftDensity β u) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    unfold g
    rw [density_scale hβ ht, ENNReal.ofReal_mul hc.le, mul_left_comm]
  have hh := congrArg (fun z => ENNReal.ofReal (t ^ Fintype.card V) * z) (h.symm.trans h')
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show t ^ Fintype.card V * c = 1
    from mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul, one_mul] at hh
  exact hh

end Entangled.ContinuousGrid
