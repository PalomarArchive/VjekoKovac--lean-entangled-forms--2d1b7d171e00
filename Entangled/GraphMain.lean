module

public import Entangled.GraphMainPoint
public import Entangled.GraphMainBudget

/-!
# The integrated Hessian in the complementary projection estimate

At s the single triangle side and the product of all remaining arms
form two disjoint nonempty groups. The larger matrix that retains
all the outside coordinates is dominated by this fixed vertex test,
up to the square of the mass bound.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Matrix Spectral Atom.Triangle Arms

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {a b β δ : ℝ} [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hs : s ∈ P)

include hτ hm hn hS hL ha hab hβ hs

theorem main_test (he : touch G r D.e) (hnse : ¬ touch G s D.e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (h₁ : Joined G s r) (h₂ : Joined G s t)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    Majorant (D.law a b β) (fun u =>
      let d := (D.graph u).inside he s t
      let q := (D.graph u).incidence he hnse hrt
      rowHessian δ (fromCols d.F (Modes.attach (Modes.lifted d.mass q.U) d.J)) q.D)
      (mainCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + Real.log (2/δ))^4) := by
  classical
  obtain ⟨A,hA⟩ := main_arm_exists hrs.symm h₁
  have hc := D.main_join_majorant S hτ hm hn hS hL ha hab hβ hs A
    (Arms.block h₂ r (fun _ => True)) () none (main_disjoint hrt hst h₂ A hA) hd hd'
  exact hc.le fun u => D.main_point u he hnse hrs hrt hst h₂ A hA hd

end Entangled.ContinuousGrid.WindowData
