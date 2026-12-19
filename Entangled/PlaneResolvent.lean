module

public import Entangled.PlaneStarCost
public import Entangled.PlaneRareGrowth
public import Entangled.PlaneRowModel

/-!
# Integrated heat bound for a distinguished-edge resolvent

The empty product of ordinary columns is allowed. Uniformity in the
resolvent parameter at this stage is essential for the recovery step.
The only incidence assumptions are those of a star fitting the
distinguished edge in one of the two orientations.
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
    (A : RareStar V (Fin (m+2))) {rev : Bool}
    (fit : A.Fits D rev) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)

include fit hl hlb hf

theorem rare_heat :
    let T := D.model A.r β hα (A.functional l)
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (rareCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S)) :=
  D.rare_heat_of_growth S hτ hm hn hS hL ha hab hβ hα A fit hl hlb hf
    (A.growth D fit hα hn hl hlb hf β hL ha b hβ)

theorem rare_heat_law :
    Column.Budget (D.law a b β) A.r (fun _ => (D.model A.r β hα (A.functional l)).vel)
      (D.originalQ A.r hα (A.functional l) β)
      (rareCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S)) :=
  D.budget_law A.r hα (A.functional l) ha hβ
    (D.rare_heat S hτ hm hn hS hL ha hab hβ hα A fit hl hlb hf)

end Entangled.ContinuousGrid.WindowData
