module

public import Entangled.PlaneScaleTotal
public import Entangled.PlaneScaleTrace

/-!
# Uniform coefficients for one- and two-block trace-log estimates

Replace each block cardinality by the number of graph edges. The
resulting graph constant is independent of the partition, the Gaussian
variance multipliers, the cell counts and the chosen regularization.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Motion Set Real

variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : Graph V E} {r : V} {β δ k H R : ℝ}

omit [Fintype V] in
theorem IncidentBlock.limit_le (A : IncidentBlock G r I) :
    starLimit I ≤ starLimit E := by
  have hc := Fintype.card_le_of_injective A.edge A.edge.injective
  unfold starLimit Axis.groupSize
  gcongr
  all_goals norm_num

omit [Fintype V] in
theorem IncidentBlock.limit_double (A : IncidentBlock G r I) :
    starLimit I ≤ 2 * starLimit E :=
  A.limit_le.trans (le_mul_of_one_le_left (starLimit_nonneg E) (by norm_num))

omit [Fintype V] in
theorem IncidentBlock.limit_pair (A : IncidentBlock G r I) (B : IncidentBlock G r J) :
    starLimit I + starLimit J ≤ 2 * starLimit E := by
  rw [two_mul]
  exact add_le_add A.limit_le B.limit_le

namespace WindowData

def starBase (G : Graph V E) :=
  (3+2*(1+(starCoeff G + starCoeff G))^2) * starCoeff G

def logBase (H k : ℝ) :=
  (1+k) * ((H^2 + 4*H) * (3+2*H^2) * H) +
    k^2 / 2 * (12 * H^2 * (3+2*H^2) * H)

theorem logBase_nonneg (hH : 0 ≤ H) (hk : 0 ≤ k) : 0 ≤ logBase H k := by
  unfold logBase
  positivity

theorem logBase_mono (hH : 0 ≤ H) (hR : H ≤ R) (hk : 0 ≤ k) :
    logBase H k ≤ logBase R k := by
  have hr := hH.trans hR
  unfold logBase
  gcongr

theorem logBase_growth (hH : 0 ≤ H) (hk : 0 ≤ k) (hβ : 0 < β) :
    logBase H (k * (1+β)) ≤ logBase H k * (1+β)^2 := by
  unfold logBase
  rw [add_mul _ _ ((1+β)^2), mul_right_comm (1+k) _ ((1+β)^2)]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) (le_of_eq (by ring))
  nlinarith [mul_nonneg hk (sq_nonneg β)]

theorem logCost_growth (hH : 0 ≤ H) (hR : H ≤ R) (hk : 0 ≤ k) (hβ : 0 < β)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    logCost H δ (k*(1+β)) ≤ logBase R k * (1+β)^2 * log (2/δ) :=
  mul_le_mul_of_nonneg_right
    ((logBase_mono hH hR (by positivity : 0 ≤ k * (1+β))).trans
      (logBase_growth (hH.trans hR) hk hβ))
    (log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith)))

variable [DecidableEq V] (G : Graph V E) (L : Forms V)

def logCoeff := heatCoeff G L (2 * starBase G)
  (logBase (2 * starLimit E) 0) (logBase (2 * starLimit E) (Reference.velocityCost L))

theorem logCoeff_nonneg : 0 ≤ logCoeff G L := by
  have ht := starCoeff_pos G
  have hH := mul_nonneg zero_le_two (starLimit_nonneg E)
  unfold logCoeff
  refine heatCoeff_nonneg G L ?_ (logBase_nonneg hH le_rfl)
    (logBase_nonneg hH (zero_le_one.trans (Reference.velocityCost_one L)))
  unfold starBase
  positivity

variable [Nonempty E] (n m : ℕ) (S : E → Finset (Fin (m+1) × Fin (m+1)))

theorem log_total_le {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 2 * starLog G δ)
    (hH : 0 ≤ H) (hR : H ≤ 2 * starLimit E)
    (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    totalCost G L n m S β b (logCost H δ 0)
      (logCost H δ (Reference.velocityCost L * (1+β))) ≤
      logCoeff G L * (1+β)^2 * log (2/δ) * restrictedCost 2 (areas n m S) := by
  have hl := log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  have hk := zero_le_one.trans (Reference.velocityCost_one L)
  unfold logCoeff
  refine total_le G L n m S hβ hl hb (logCost_nonneg hH hd hd' le_rfl)
    (logCost_nonneg hH hd hd' (by positivity)) ?_ ?_ (logCost_growth hH hR hk hβ hd hd')
  · exact hb'.trans_eq (by unfold starBase starLog; ring)
  · exact mul_le_mul_of_nonneg_right (logBase_mono hH hR le_rfl) hl

theorem star_total_le (A : IncidentBlock G r I) (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    totalCost G L n m S β (starLog G δ) (logCost (starLimit I) δ 0)
      (logCost (starLimit I) δ (Reference.velocityCost L * (1+β))) ≤
      logCoeff G L * (1+β)^2 * log (2/δ) * restrictedCost 2 (areas n m S) :=
  log_total_le G L n m S (starLog_nonneg G hd hd')
    (le_mul_of_one_le_left (starLog_nonneg G hd hd') (by norm_num))
    (starLimit_nonneg I) A.limit_double hβ hd hd'

theorem join_total_le (A : IncidentBlock G r I) (B : IncidentBlock G r J)
    (hβ : 0 < β) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    totalCost G L n m S β (2 * starLog G δ) (logCost (starLimit I + starLimit J) δ 0)
      (logCost (starLimit I + starLimit J) δ (Reference.velocityCost L * (1+β))) ≤
      logCoeff G L * (1+β)^2 * log (2/δ) * restrictedCost 2 (areas n m S) :=
  log_total_le G L n m S (mul_nonneg zero_le_two (starLog_nonneg G hd hd')) le_rfl
    (add_nonneg (starLimit_nonneg I) (starLimit_nonneg J)) (A.limit_pair B) hβ hd hd'

end WindowData
end Entangled.ContinuousGrid
