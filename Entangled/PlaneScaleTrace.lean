module

public import Entangled.PlaneScaleTest
public import Entangled.PlaneColumnModel

/-!
# The two weight-motion hypotheses for the trace logarithm

The test associated with a row derivative is the transpose of the test
for the whole product. For any other vertex, select its incident column
independently in each block. This includes the case where that vertex
is absent from both blocks.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} {β δ : ℝ} {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (A : IncidentBlock G r I) (B : IncidentBlock G r J)

theorem star_motion (hn : 0 < n) (hβ : 0 ≤ β) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    D.MotionBound r β hα (D.starFunctional A δ) (logCost (starLimit I) δ 0)
      (logCost (starLimit I) δ (Reference.velocityCost L * (1+β))) := by
  have hk : 0 ≤ Reference.velocityCost L * (1+β) :=
    mul_nonneg (zero_le_one.trans (Reference.velocityCost_one L)) (by positivity)
  constructor
  · intro t p ht h v W
    exact (D.starFamily_row hα A p ht h v hn hd).time_cost hd hd'
  · intro t p ht h v i W
    rw [D.curve_model_Q r β hα (D.starFunctional A δ) p ht h v i]
    by_cases hi : i = r
    · subst i
      exact (D.starFamily_row hα A p ht h v hn hd).space_cost hd hd' hk
    exact (D.starFamily_column hα A p ht h v hn hd i hi).space_cost hd hd' hk

theorem join_motion (hn : 0 < n) (hβ : 0 ≤ β) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    D.MotionBound r β hα (D.joinFunctional A B δ) (logCost (starLimit I + starLimit J) δ 0)
      (logCost (starLimit I + starLimit J) δ (Reference.velocityCost L * (1+β))) := by
  have hk : 0 ≤ Reference.velocityCost L * (1+β) :=
    mul_nonneg (zero_le_one.trans (Reference.velocityCost_one L)) (by positivity)
  constructor
  · intro t p ht h v W
    exact (D.joinFamily_row hα A B p ht h v hn hd).time_cost hd hd'
  · intro t p ht h v i W
    rw [D.curve_model_Q r β hα (D.joinFunctional A B δ) p ht h v i]
    by_cases hi : i = r
    · subst i
      exact (D.joinFamily_row hα A B p ht h v hn hd).space_cost hd hd' hk
    exact (D.joinFamily_column hα A B p ht h v hn hd i hi).space_cost hd hd' hk

end Entangled.ContinuousGrid.WindowData
