module

public import Entangled.PlaneCharge

/-!
# Graph-dependent coefficients in the integrated heat bound

The two boundary terms and the weighted variation enter with different
constants. The time coefficient pays the first absolute Gaussian moment.
Only the spatial coefficient may be quadratic in 1 + β.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (L : Forms V)

/-- The coefficient after removing the restricted cost, (1+β)² and ℓ. -/
def heatCoeff (b₀ A₀ C₀ : ℝ) :=
  (2*b₀ + 8*(A₀*(1+Fintype.card V) + Fintype.card V*C₀)) * (allEdgeBudget G L).toReal

theorem heatCoeff_nonneg {b₀ A₀ C₀ : ℝ} (hb : 0 ≤ b₀) (hA : 0 ≤ A₀) (hC : 0 ≤ C₀) :
    0 ≤ heatCoeff G L b₀ A₀ C₀ := by
  unfold heatCoeff
  positivity

theorem shiftLoss_nonneg (β : ℝ) : 0 ≤ shiftLoss V β := by
  unfold shiftLoss
  positivity

variable [Nonempty E] (n m : ℕ) (S : E → Finset (Fin (m+1) × Fin (m+1)))

def totalCost (β b A C : ℝ) :=
  2 * (ENNReal.ofReal b * cost G L n m S).toReal +
    ((8 * cost G L n m S) * ENNReal.ofReal (A * shiftLoss V β + Fintype.card V * C)).toReal

omit [Fintype V] in
theorem restrictedCost_two_nonneg : 0 ≤ restrictedCost 2 (areas n m S) := by
  unfold restrictedCost
  dsimp only
  rw [Real.rpow_two]
  exact mul_nonneg (Finset.le_inf' _ _ (fun i _ => by unfold areas; positivity)) (sq_nonneg _)

/-- It is enough to bound the endpoint and time coefficients by
multiples of ℓ and the spatial one by a multiple of (1+β)²ℓ. -/
theorem total_le {β b A C b₀ A₀ C₀ ℓ : ℝ} (hβ : 0 < β) (_hℓ : 0 ≤ ℓ)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hb' : b ≤ b₀ * ℓ) (hA' : A ≤ A₀ * ℓ) (hC' : C ≤ C₀ * (1+β)^2 * ℓ) :
    totalCost G L n m S β b A C ≤
      heatCoeff G L b₀ A₀ C₀ * (1+β)^2 * ℓ * restrictedCost 2 (areas n m S) := by
  have hn := restrictedCost_two_nonneg n m S
  have hu := shiftLoss_nonneg (V := V) β
  have he := (allEdgeBudget G L).toReal_nonneg
  have hk : shiftLoss V β ≤ (1 + Fintype.card V) * (1+β)^2 := by
    refine (shiftLoss_bound (V := V) hβ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith
  have h₀ : b ≤ b₀ * ℓ * (1+β)^2 :=
    hb'.trans (le_mul_of_one_le_right (hb.trans hb') (by nlinarith))
  have h₁ := mul_le_mul hA' hk hu (hA.trans hA')
  have h₂ : (8:ℝ≥0∞).toReal = 8 := by norm_num
  have h₃ : 0 ≤ A * shiftLoss V β + Fintype.card V * C := by positivity
  unfold totalCost cost
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal h₃, h₂]
  let g := (allEdgeBudget G L).toReal * restrictedCost 2 (areas n m S)
  have hg : 0 ≤ g := mul_nonneg he hn
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ hg) zero_le_two)
    (mul_le_mul_of_nonneg_left (add_le_add h₁
      (mul_le_mul_of_nonneg_left hC' (Nat.cast_nonneg (Fintype.card V))))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hg))).trans_eq ?_
  unfold g heatCoeff
  ring

variable [DecidableEq V]

def scalarCoeff := heatCoeff G L (4^8) (4 * (4^8*2)^3)
  (Reference.velocityCost L * (12 * (4^8*2)^3))

omit [Nonempty E] in
theorem scalarCoeff_nonneg : 0 ≤ scalarCoeff G L := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  exact heatCoeff_nonneg G L (by positivity) (by positivity) (by positivity)

theorem scalar_total_le {β : ℝ} (hβ : 0 < β) :
    totalCost G L n m S β (4^8) (4 * (4^8*2)^3)
      ((Reference.velocityCost L * (1+β)) * (12 * (4^8*2)^3)) ≤
      scalarCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S) := by
  have hk := zero_le_one.trans (Reference.velocityCost_one L)
  unfold scalarCoeff
  rw [← mul_one (heatCoeff _ _ _ _ _ * (1+β)^2)]
  refine total_le G L n m S hβ zero_le_one (by positivity) (by positivity) (by positivity)
    (by rw [mul_one]) (by rw [mul_one]) ?_
  rw [mul_one, mul_right_comm (Reference.velocityCost L)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end Entangled.ContinuousGrid.WindowData
