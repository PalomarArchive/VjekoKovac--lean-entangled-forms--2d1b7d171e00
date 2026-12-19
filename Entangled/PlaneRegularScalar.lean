module

public import Entangled.PlaneRegular
public import Entangled.PlaneRegularTriple
public import Entangled.PlaneIBPPair
public import Entangled.MoveScalarGrid
public import Entangled.MoveEdge

/-!
# Integrable majorants for the scalar model

Every term retains the same two bounded labels. Their enlarged masses
provide an integrable majorant independent of the chosen shift after
integration in the centre plane. Dependence on the lower cutoff here
is only for absolute integrability on a fixed grid.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Set

variable {V : Type} [DecidableEq V] {m : ℕ} (n : ℕ) {t τ H : ℝ} {α : V → ℝ}
    {U : Fin (m+2) → Fin (m+2) → ℝ}

theorem coneData_weight_bounds (a b : V) (ht : 0 < t) (p : V → ℝ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (j : V) (x : Fin (m+2)) :
    let W := coneData n τ U a b (t,p)
    τ/2 ≤ W.2 j x ∧ W.2 j x ≤ 1 := by
  have hh := Ioc_subset_Icc_self hτ
  simp only [coneData]
  split
  · exact endpoint_bounds n hh hU x ht _
  split
  · exact endpoint_bounds n hh (fun i j => hU j i) x ht _
  have hn := normal_bounds n hh hU ht (p a) (p b)
  exact ⟨(half_le_self hh.1).trans hn.1, hn.2⟩

theorem coneData_density_bounds (a b : V) (ht : 0 < t) (p : V → ℝ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (j : V) (x : Fin (m+2)) :
    let W := coneData n τ U a b (t,p)
    0 < W.2 j x / W.1 ∧ |W.2 j x / W.1| ≤ τ⁻¹ := by
  intro W
  have hn : τ ≤ W.1 := (normal_bounds n (Ioc_subset_Icc_self hτ) hU ht (p a) (p b)).1
  have hw := coneData_weight_bounds n a b ht p hτ hU j x
  have hg : 0 < W.2 j x / W.1 :=
    div_pos ((half_pos hτ.1).trans_le hw.1) (hτ.1.trans_le hn)
  refine ⟨hg, ?_⟩
  rw [abs_of_pos hg, ← one_div]
  exact div_le_div₀ zero_le_one hw.2 hτ.1 hn

variable [Fintype V]

theorem Reference.scalar_bound (ht : 0 < t) (p : V → ℝ)
    {γ : V → Fin (m+2) → ℝ} (hH : 0 ≤ H) (hγ : ∀ j a, |γ j a| ≤ H)
    (r i : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (hl : ∀ b, K 0 b = 0) (hr : ∀ a, K a 0 = 0)
    (hα : ∀ j, α j ∈ Icc (1:ℝ) 2) :
    let R := grid n m γ α (fun j => zero_lt_one.trans_le (hα j).1)
    let E := scalar r i K
    let B := (H * 4^8)^3 * boundedPair n m t (p r) (p i)
    |E (R.mass t p)| ≤ B ∧ (∀ j, |R.A E t p j| ≤ 3 * B) ∧
      (∀ j, |R.P E t p j| ≤ 3 * B) ∧ (∀ j k, |R.Q E t p j k| ≤ 6 * B) := by
  intro R E B
  refine R.scalar_dom r i t p (fun j => enlargedMass n m t (p j))
    (fun j => enlargedMass_nonneg n m ht _) (fun j => enlargedMass_sum n m ht _)
    hK hl hr (C := H * 4^8) (by positivity) ?_ ?_ ?_
  · intro j a
    change |γ j a * varianceMass n m α t p j a| ≤ _
    rw [abs_mul, abs_of_nonneg (varianceMass_nonneg n m hα ht p j a), mul_assoc]
    exact mul_le_mul (hγ j a) (varianceMass_le_enlarged n m hα ht p j a)
      (varianceMass_nonneg n m hα ht p j a) hH
  · intro k j a
    by_cases hj : j = k
    · simp only [R, grid, first, ite_eq_left hj]
      rw [mul_left_comm t, abs_mul, mul_assoc]
      exact mul_le_mul (hγ j a)
        (signed_cell_le n m (hα j).1 (hα j).2 ht (p j) a) (abs_nonneg _) hH
    simp only [first, ite_eq_right hj, mul_zero, abs_zero]
    exact mul_nonneg (by positivity) (enlargedMass_nonneg n m ht _ _)
  · intro k j a
    by_cases hj : j = k
    · simp only [R, grid, second, ite_eq_left hj]
      rw [mul_left_comm (t^2), abs_mul, mul_assoc]
      exact mul_le_mul (hγ j a)
        (gaussianCell_second_le_enlarged_grid n m (hα j).1 (hα j).2 ht (p j) a)
        (abs_nonneg _) hH
    simp only [second, ite_eq_right hj, mul_zero, abs_zero]
    exact mul_nonneg (by positivity) (enlargedMass_nonneg n m ht _ _)

/-- The majorant applies to the actual weight map at every positive time,
including points where the weights need not be differentiable. -/
theorem coneData_scalar_bound (a b : V) (ht : 0 < t) (p : V → ℝ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0:ℝ) 1)
    (r i : V) (K : Fin (m+2) → Fin (m+2) → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (hl : ∀ b, K 0 b = 0) (hr : ∀ a, K a 0 = 0)
    (hα : ∀ j, α j ∈ Icc (1:ℝ) 2) :
    let W := coneData n τ U a b (t,p)
    let R := W.reference n α (fun j => zero_lt_one.trans_le (hα j).1)
    let E := Reference.scalar r i K
    let B := (τ⁻¹ * 4^8)^3 * boundedPair n m t (p r) (p i)
    |E (R.mass t p)| ≤ B ∧ (∀ j, |R.A E t p j| ≤ 3 * B) ∧
      (∀ j, |R.P E t p j| ≤ 3 * B) ∧ (∀ j k, |R.Q E t p j k| ≤ 6 * B) := by
  intro W R E B
  exact Reference.scalar_bound n ht p (γ := fun i a => W.2 i a / W.1)
    (inv_nonneg.mpr hτ.1.le) (fun j x => (coneData_density_bounds n a b ht p hτ hU j x).2)
    r i K hK hl hr hα

end Entangled.ContinuousGrid
