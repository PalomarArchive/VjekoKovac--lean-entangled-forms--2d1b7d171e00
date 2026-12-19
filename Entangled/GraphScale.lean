module

public import Entangled.PlaneRowSteps
public import Entangled.PlaneVertexCost

/-!
# One regularization for both triangle estimates

Put B = 4⁸. Start the low-mode sum at B for exterior edges, and
at B/K after normalizing a distinguished edge that meets the triangle.
The same δ works for both. At level zero it also works for the
complementary high modes.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Real Atom.Triangle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {β a b δ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem K_one : 1 ≤ D.K := le_trans (by norm_num) D.K_ge_two

def bandScale (j : ℕ) := D.regularization j / D.K ^ 2

omit [Fintype V] [DecidableEq V] in
theorem bandScale_bounds (j : ℕ) :
    0 < D.bandScale j ∧ D.bandScale j ≤ 1/2 ∧
    D.K * D.bandScale j ≤ ((4^8 / D.K) * (1/2)^j / 2)^2 := by
  obtain ⟨hl,hu,he⟩ := D.regularization_bounds j
  have hk := D.K_one
  unfold bandScale
  refine ⟨by positivity, (div_le_self hl.le (one_le_pow₀ hk)).trans hu, ?_⟩
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right he (sq_nonneg D.K)).trans_eq (by ring)

omit [Fintype V] [DecidableEq V] in
theorem exterior_band (j : ℕ) :
    D.K * D.bandScale j ≤ (4^8 * (1/2)^j / 2)^2 := by
  apply (D.bandScale_bounds j).2.2.trans
  have hk := D.K_one
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) hk) (by positivity)) zero_le_two) 2

omit [Fintype V] [DecidableEq V] in
theorem high_band : D.K * D.bandScale 0 ≤ (4^8 / D.K)^2 := by
  have hk := D.K_one
  refine (D.bandScale_bounds 0).2.2.trans ?_
  rw [pow_zero,mul_one]
  exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) one_le_two) 2

omit [Fintype V] [DecidableEq V] in
theorem bandScale_log (hh : 1 ≤ D.H) (j : ℕ) :
    D.H + log (2 / D.bandScale j) ≤ 10 * (D.H + j) := by
  have hk := D.K_one
  have h := (D.regularization_bounds j).1
  rw [bandScale, div_div_eq_mul_div, mul_div_right_comm, log_mul (by positivity) (by positivity),
    log_pow, D.log_K]
  push_cast
  linarith only [D.regularization_log hh j, Nat.cast_nonneg (α := ℝ) j]

omit [Fintype V] [DecidableEq V] in
theorem band_loss (hh : 1 ≤ D.H) (j : ℕ) :
    (D.H + log (2 / D.bandScale j))^4 ≤ 10^4 * (D.H + j)^4 := by
  have h := D.bandScale_bounds j
  have hl : 0 ≤ log (2 / D.bandScale j) := log_nonneg ((one_le_div h.1).mpr (h.2.1.trans (by norm_num)))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (D.bandScale_log hh j) _

variable [Nonempty E] (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

omit [Fintype V] [DecidableEq V] [Nonempty E] in
theorem area_ge_zero : 0 ≤ areas n m S D.e := by unfold areas; positivity

include hτ hm
omit [Fintype V] [DecidableEq V] in
theorem fifth_nonneg : 0 ≤ restrictedCost 5 (areas n m S) := by
  rw [D.cost_five_eq S hτ hm]
  exact mul_nonneg (D.area_ge_zero S) (pow_nonneg (zero_le_one.trans (D.H_ge_one S hτ)) _)

omit [Fintype V] [DecidableEq V] in
theorem high_loss {C : ℝ} (hc : 0 ≤ C) (β : ℝ) :
    C * (1+β)^4 * areas n m S D.e * (D.H + log (2 / D.bandScale 0))^4 ≤
      (C * 10^4) * (1+β)^4 * restrictedCost 5 (areas n m S) := by
  have hh := D.H_ge_one S hτ
  have ha := D.area_ge_zero S
  have h := D.band_loss hh 0
  rw [Nat.cast_zero, add_zero] at h
  rw [D.cost_five_eq S hτ hm]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (show 4 ≤ (5:ℕ) by decide)) (by positivity))) (by positivity)).trans_eq ?_
  ring

end Entangled.ContinuousGrid.WindowData
