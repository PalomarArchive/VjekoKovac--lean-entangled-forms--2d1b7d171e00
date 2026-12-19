module

public import Entangled.PlaneGridHeat
public import Entangled.PlaneColumnEndpoint
public import Entangled.PlaneScaleUniform
public import Entangled.PlaneScaleTrace
public import Entangled.PlaneRareMotion
public import Entangled.PlaneRareEndpoint

/-!
# Graph-uniform constants for the three matrix estimates

Only the integrability arguments use nonuniform constants. For
the normalized stars there is a single logarithmic loss. For the
resolvent the integrated heat constant is uniform even at small λ.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} {β a b δ l : ℝ} {α : V → ℝ}
variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

variable (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)

section Log
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (A : IncidentBlock G r I) (B : IncidentBlock G r J)
include hd hd'

theorem star_heat_of_growth (i : I)
    (hg : (D.model r β hα (D.starFunctional A δ)).Growth a b) :
    let T := D.model r β hα (D.starFunctional A δ)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (logCoeff G L * (1+β)^2 * Real.log (2/δ) * restrictedCost 2 (areas n m S)) := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  exact grid_heat S hτ hm hn hS hL ha hab hβ
    (D.admissible_star A β hα hn hd) hg (D.star_motion hα A hn hβ.le hd hd')
    (logCost_nonneg (starLimit_nonneg I) hd hd' le_rfl)
    (logCost_nonneg (starLimit_nonneg I) hd hd' (by positivity))
    (fun _ ht => D.star_endpoint_model A β hα S hτ hm hn hS hL hd hd' i ht)
    (star_total_le G L n m S A hβ hd hd')

theorem join_heat_of_growth (i : I) (j : J)
    (hg : (D.model r β hα (D.joinFunctional A B δ)).Growth a b) :
    let T := D.model r β hα (D.joinFunctional A B δ)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (logCoeff G L * (1+β)^2 * Real.log (2/δ) * restrictedCost 2 (areas n m S)) := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  have he := add_nonneg (starLimit_nonneg I) (starLimit_nonneg J)
  refine grid_heat S hτ hm hn hS hL ha hab hβ
    (D.admissible_join A B β hα hn hd) hg (D.join_motion hα A B hn hβ.le hd hd')
    (logCost_nonneg he hd hd' le_rfl)
    (logCost_nonneg he hd hd' (by positivity)) ?_
    (join_total_le G L n m S A B hβ hd hd')
  intro t ht
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm 2, mul_assoc]
  exact D.join_endpoint_model A B β hα S hτ hm hn hS hL hd hd' i j ht

end Log

theorem rare_heat_of_growth (A : RareStar V (Fin (m+2))) {rev : Bool}
    (fit : A.Fits D rev) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)
    (hg : (D.model A.r β hα (A.functional l)).Growth a b) :
    let T := D.model A.r β hα (A.functional l)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (rareCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S)) := by
  have hc := zero_le_one.trans (Reference.velocityCost_one L)
  have hp := pathCost_nonneg A.s hl.le
  have hj : Fintype.card A.s ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_le_univ _
  refine grid_heat S hτ hm hn hS hL ha hab hβ
    (A.admissible D fit hα β hn hl hlb) hg (A.motion D fit hα hn hl hlb hf β hβ.le)
    hp (by positivity) ?_ (rare_total_le G L n m S A.s hj hβ hl hlb)
  intro t ht
  rw [Fintype.card_coe]
  exact A.endpoint D fit β hα hn hl hlb hf S hτ hm hS hL ht

end Entangled.ContinuousGrid.WindowData
