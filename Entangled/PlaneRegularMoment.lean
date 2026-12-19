module

public import Entangled.PlaneRegularFourth
public import Entangled.PlaneRegularScalar

/-!
# Uniform root factors for the plane derivatives

A single enlarged mass covers the density, a first insertion, the
insertion in the second centre derivative direction, and a double
insertion at the same vertex. The constant here is only used to
establish integrability before the heat inequality is applied.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set Real

def rootCost (τ : ℝ) := √(τ⁻¹ * 8^10)
theorem rootCost_nonneg (τ : ℝ) : 0 ≤ rootCost τ := sqrt_nonneg _

section Algebra
variable {τ γ M N x : ℝ} (hτ : 0 < τ) (hg : 0 < γ) (hγ : γ ≤ τ⁻¹)
    (hM : 0 ≤ M)

include hτ hg hγ hM in
private theorem root_control (h : x^2 * M ≤ 8^10 * N) :
    |x * √(γ*M)| ≤ rootCost τ * √N := by
  rw [← Real.sqrt_sq_eq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hg.le hM),
    rootCost, ← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  rw [mul_left_comm, mul_assoc τ⁻¹]
  exact mul_le_mul hγ h (by positivity) (by positivity)

include hτ hg hγ hM in
private theorem root_insert (h : (x/M)^2 * M ≤ 8^10 * N) :
    |γ * x / (2 * √(γ*M))| ≤ rootCost τ * √N := by
  have he : γ * x / (2 * √(γ*M)) = (x/M * √(γ*M))/2 := by
    rcases hM.eq_or_lt with e|hp
    · simp [← e]
    have hs := sqrt_pos_of_pos (mul_pos hg hp)
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  rw [he, abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (half_le_self (abs_nonneg _)).trans (root_control hτ hg hγ hM h)

include hτ hg hγ hM in
private theorem root_double (h : (x/M)^4 * M ≤ 8^10 * N) :
    |γ * x * (γ * x) / (4 * √(γ*M)^3)| ≤ rootCost τ * √N := by
  have he : γ * x * (γ * x) / (4 * √(γ*M)^3) = ((x/M)^2 * √(γ*M))/4 := by
    rcases hM.eq_or_lt with e|hp
    · simp [← e]
    have hs := sqrt_pos_of_pos (mul_pos hg hp)
    field_simp
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_sqrt (by positivity)]
    ring
  rw [he, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  refine (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans ?_
  exact root_control hτ hg hγ hM (by rw [← pow_mul]; exact h)

end Algebra

variable {V : Type} [DecidableEq V] {m : ℕ} (n : ℕ) {t τ : ℝ} {α : V → ℝ}
    {U : Fin (m+2) → Fin (m+2) → ℝ}

theorem coneData_roots (a b : V) (ht : 0 < t) (p : V → ℝ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (hα : ∀ j, α j ∈ Icc (1:ℝ) 2) (i : V) (x : Fin (m+2)) :
    let W := coneData n τ U a b (t,p)
    let R := W.reference n α (fun j => zero_lt_one.trans_le (hα j).1)
    let X := R.mass t p i x
    let B := rootCost τ * √(enlargedMass n m t (p i) x)
    √X ≤ B ∧
      (∀ j, |t * R.first t p j i x / (2*√X)| ≤ B) ∧
      (∀ j, |t^2 * R.second t p j i x / (2*√X)| ≤ B) ∧
      (∀ j k, |(t * R.first t p j i x) * (t * R.first t p k i x) / (4 * √X^3)| ≤ B) := by
  intro W R X B
  let γ := W.2 i x / W.1
  let M := varianceMass n m α t p i x
  let N := enlargedMass n m t (p i) x
  have hM : 0 ≤ M := varianceMass_nonneg n m hα ht p i x
  have hN : 0 ≤ N := enlargedMass_nonneg n m ht _ _
  have hB : 0 ≤ B := mul_nonneg (rootCost_nonneg _) (sqrt_nonneg _)
  have hc : 4^8 * N ≤ 8^10 * N := mul_le_mul_of_nonneg_right (by norm_num) hN
  obtain ⟨hg,hg'⟩ := coneData_density_bounds n a b ht p hτ hU i x
  have hγ : γ ≤ τ⁻¹ := (le_abs_self _).trans hg'
  have hu := gaussianCell_higher_moments (μ := cellMeasure n m x)
    MeasureTheory.Measure.restrict_le_self (hα i).1 (hα i).2 ht (p i)
  rw [← enlargedMass_cell] at hu
  refine ⟨?_,fun j => ?_,fun j => ?_,fun j k => ?_⟩
  · have hm : (1:ℝ)^2 * M ≤ 8^10 * N := by
      rw [one_pow, one_mul]
      exact (varianceMass_le_enlarged n m hα ht p i x).trans hc
    have hu := root_control hτ.1 hg hγ hM hm
    rw [one_mul, abs_of_nonneg (sqrt_nonneg _)] at hu
    exact hu
  · by_cases hi : i = j
    · have h := gaussianCell_direction_sq_grid n m (hα i).1 (hα i).2 ht (p i) x
      rw [add_mul, one_mul] at h
      simp only [Reference.first, ite_eq_left hi]
      rw [mul_left_comm t]
      exact root_insert hτ.1 hg hγ hM (((le_add_of_nonneg_left hM).trans h).trans hc)
    simpa only [Reference.first, ite_eq_right hi, mul_zero, zero_div, abs_zero] using hB
  · by_cases hi : i = j
    · simp only [Reference.second, ite_eq_left hi]
      rw [mul_left_comm (t^2)]
      exact root_insert hτ.1 hg hγ hM hu.2
    simpa only [Reference.second, ite_eq_right hi, mul_zero, zero_div, abs_zero] using hB
  · by_cases hi : i = j
    · by_cases hk : i = k
      · simp only [Reference.first, ite_eq_left hi, ite_eq_left hk]
        rw [mul_left_comm t (R.γ i x)]
        exact root_double hτ.1 hg hγ hM hu.1
      simpa only [Reference.first, ite_eq_right hk, mul_zero, zero_div, abs_zero] using hB
    simpa only [Reference.first, ite_eq_right hi, mul_zero, zero_mul, zero_div, abs_zero] using hB

end Entangled.ContinuousGrid
