module

public import Entangled.PlaneScaleLog
public import Entangled.MovePathMotion

/-!
# Uniform coefficients for the resolvent heat estimate

The ordinary columns have distinct vertex labels. The number of
columns is therefore at most the graph's vertex count. All admissible
positive resolvent parameters are bounded by one, so even the
coefficient of the weight variation is uniform over the interpolation
nodes used to recover the row.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Motion Set

variable {V E : Type} [Fintype V] [Fintype E] {l β : ℝ}

theorem pathCost_nonneg (J : Type) [Fintype J] (hl : 0 ≤ l) : 0 ≤ pathCost J l := by
  unfold pathCost Spectral.MoveDual.cost Axis.groupSize
  positivity

theorem pathCost_bound (J : Type) [Fintype J] (hj : Fintype.card J ≤ Fintype.card V)
    (hl : 0 < l) (hl' : l * (4^8)^2 ≤ 1/4) : pathCost J l ≤ pathCost V 1 := by
  have ht : l ≤ 1 := by linarith
  unfold pathCost Spectral.MoveDual.cost Axis.groupSize
  gcongr
  all_goals norm_num

variable [DecidableEq V] (G : Graph V E) (L : Forms V)

def rareCoeff := heatCoeff G L (((4:ℝ)^8) ^ Fintype.card V * (2 * 4^8))
  (pathCost V 1) (Reference.velocityCost L * (6 * pathCost V 1))

theorem rareCoeff_nonneg : 0 ≤ rareCoeff G L := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  have hp := pathCost_nonneg V (show (0:ℝ) ≤ 1 from zero_le_one)
  unfold rareCoeff
  exact heatCoeff_nonneg G L (by positivity) hp (by positivity)

variable [Nonempty E] (n m : ℕ) (S : E → Finset (Fin (m+1) × Fin (m+1)))

theorem rare_total_le (J : Type) [Fintype J] (hj : Fintype.card J ≤ Fintype.card V)
    (hβ : 0 < β) (hl : 0 < l) (hl' : l * (4^8)^2 ≤ 1/4) :
    totalCost G L n m S β (((4:ℝ)^8) ^ Fintype.card J * (2 * 4^8))
      (pathCost J l) ((Reference.velocityCost L * (1+β)) * (6 * pathCost J l)) ≤
      rareCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S) := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  have hp := pathCost_nonneg J hl.le
  have hq := pathCost_bound J hj hl hl'
  have hu := hp.trans hq
  unfold rareCoeff
  rw [← mul_one (heatCoeff _ _ _ _ _ * (1+β)^2)]
  refine total_le G L n m S hβ zero_le_one (by positivity) hp (by positivity) ?_ ?_ ?_
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
  · rwa [mul_one]
  rw [mul_one, mul_right_comm (Reference.velocityCost L)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) hc)
    (by nlinarith) (by positivity) (by positivity)

end Entangled.ContinuousGrid.WindowData
