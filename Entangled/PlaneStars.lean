module

public import Entangled.PlaneStarCost
public import Entangled.PlaneColumnGrowth
public import Entangled.PlaneRowOriginal

/-!
# Integrated heat bound for one and two incident blocks

No further analytic assumptions are needed. Both endpoints, all signed
integrability conditions and the derivatives of the changing weights
are discharged here. The auxiliary single-edge estimate uses exactly
the same normalizer, variances, shift law and scale window.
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

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (hd : 0 < δ) (hd' : δ ≤ 1/2)

include hd hd' hα

theorem star_heat (A : IncidentBlock G r I) (i : I) :
    let T := D.model r β hα (D.starFunctional A δ)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (logCoeff G L * (1+β)^2 * Real.log (2/δ) * restrictedCost 2 (areas n m S)) :=
  D.star_heat_of_growth S hτ hm hn hS hL ha hab hβ hα hd hd' A i
    (D.star_growth A β hα i hL hn ha b hβ hd)

theorem join_heat (A : IncidentBlock G r I) (B : IncidentBlock G r J) (i : I) (j : J) :
    let T := D.model r β hα (D.joinFunctional A B δ)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (logCoeff G L * (1+β)^2 * Real.log (2/δ) * restrictedCost 2 (areas n m S)) :=
  D.join_heat_of_growth S hτ hm hn hS hL ha hab hβ hα hd hd' A B i j
    (D.join_growth A B β hα i j hL hn ha b hβ hd)

theorem auxiliary_bound (A : IncidentBlock G r Unit) :
    Column.Diagonal (D.law a b β) (D.columnCost A α δ)
      (2 * (logCoeff G L * (1+β)^2 * Real.log (2/δ) * restrictedCost 2 (areas n m S))) :=
  D.auxiliary_column A hα hn ha hβ hd (D.star_heat S hτ hm hn hS hL ha hab hβ hα hd hd' A ())

end Entangled.ContinuousGrid.WindowData
