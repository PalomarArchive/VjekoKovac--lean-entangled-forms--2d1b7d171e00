module

public import Entangled.GraphBands
public import Entangled.GraphHigh
public import Entangled.GraphMain

/-!
# The triangle at a distinguished vertex

Bound the complementary projections at the initial scale by two
original squares and two untruncated Hessian costs. Then sum the
normalized low modes using all six triangle orderings.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Atom.Triangle Finset Spectral Matrix
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {β a b δ : ℝ}

def incidentCoeff (G : Graph V E) (L : Forms V) :=
  highCost (cap V (4^8)) (mainCoeff G L * 10^4) (pairCoeff G L) (armsCoeff G L * 10^4)

theorem incidentCoeff_nonneg (G : Graph V E) (L : Forms V) :
    0 ≤ incidentCoeff G L :=
  highCost_nonneg (cap_pos V).le (mul_nonneg (mainCoeff_nonneg G L) (by positivity))
    (pairCoeff_nonneg G L) (mul_nonneg (armsCoeff_nonneg G L) (by positivity))

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

variable (hr : r ∈ P) (hs : s ∈ P) (ht : t ∈ P)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hj : Joined G r s) (hk : Joined G r t) (hl : Joined G s t)
include hr hs ht hrs hrt hst hj hk hl
variable (he : touch G r D.e) (ho : ¬ touch G s D.e)

theorem complementary_test :
    Majorant (D.law a b β) (fun u =>
      ((D.graph u).incidence he ho hrt).budget (D.bandScale 0))
      (incidentCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  obtain ⟨hd,hd',_⟩ := D.bandScale_bounds 0
  have h₁ := (D.main_test S hτ hm hn hS hL ha hab hβ hs he ho hrs hrt hst hj.flip hl hd hd').mono
    (D.high_loss S hτ hm (mainCoeff_nonneg G L) β)
  have h₂ := D.highA_test S hτ hm hn hS hL ha hab hβ hr he ho hrs hrt hst
  have h₃ := D.highC_test S hτ hm hn hS hL ha hab hβ ht he ho hrs hrt hst
  have h₄ := (D.cost_test S hτ hm hn hS hL ha hab hβ ht hrt.symm hst.symm hrs hk.flip hl.flip
    hd hd' r (fun u => (D.graph u).normal) (fun u f _ => D.normal_entry u f)).mono
    (D.high_loss S hτ hm (armsCoeff_nonneg G L) β)
  rw [mul_assoc (incidentCoeff G L)]
  rw [mul_assoc (mainCoeff G L * 10^4)] at h₁
  rw [mul_assoc (pairCoeff G L)] at h₂ h₃
  rw [mul_assoc (armsCoeff G L * 10^4)] at h₄
  refine high_majorant (fun u => (D.graph u).inside he s t)
    (fun u => (D.graph u).incidence he ho hrt) (cap_pos V).le hd h₁ h₂ h₃ ?_
  simp_rw [D.inside_last he hrt hst]
  exact h₄

include he ho in
theorem incident_test :
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤
      ENNReal.ofReal ((incidentCoeff G L + shortCoeff V (armsCoeff G L)) *
        (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  exact D.sum_incident S hτ hm he ho hrs hrt hst (armsCoeff_nonneg G L) (incidentCoeff_nonneg G L)
    (D.complementary_test S hτ hm hn hS hL ha hab hβ hr hs ht hrs hrt hst hj hk hl he ho)
    (D.six_bands S hτ hm hn hS hL ha hab hβ hr hs ht hrs hrt hst hj hk hl
      r (fun u => (D.graph u).normal) (fun u f _ => D.normal_entry u f)
      (fun u f _ => D.normal_entry u f) (fun u f _ => D.normal_entry u f))

end Entangled.ContinuousGrid.WindowData
