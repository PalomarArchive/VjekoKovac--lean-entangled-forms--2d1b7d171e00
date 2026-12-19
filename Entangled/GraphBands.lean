module

public import Entangled.GraphWindows
public import Entangled.GraphArms

/-!
# Applying the vertex estimates to a triangle

The six orderings all have the same integrated estimate. For an outside
distinguished edge we only read ordinary tables on the arms. Otherwise
all the incident tables are the bounded ones, including S/K.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Atom.Triangle Finset Spectral Matrix
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {β a b δ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem normal_entry (u : Parameter V) (f : E) (x y : Fin (m+2)) :
    (D.graph u).normal f (x,y) = (D.weights u).boundedAt D.K f x y := by
  rfl

omit [Fintype V] [DecidableEq V] in
theorem outside_entry (he : ¬ touch G r D.e) (u : Parameter V) (f : E)
    (hf : touch G r f) (x y : Fin (m+2)) :
    (D.graph u).F f (x,y) = (D.weights u).boundedAt D.K f x y := by
  have hn : f ≠ D.e := fun h => he (h ▸ hf)
  rw [ShiftWeights.boundedAt, ite_eq_right hn]
  rfl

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

theorem six_bands (v : V) (F : Parameter V → E → Fin (m+2) × Fin (m+2) → ℝ)
    (h₁ : ∀ u f, touch G r f → ∀ x y, F u f (x,y) = (D.weights u).boundedAt D.K f x y)
    (h₂ : ∀ u f, touch G s f → ∀ x y, F u f (x,y) = (D.weights u).boundedAt D.K f x y)
    (h₃ : ∀ u f, touch G t f → ∀ x y, F u f (x,y) = (D.weights u).boundedAt D.K f x y)
    (j : ℕ) :
    Majorant (D.law a b β) (fun u =>
      Arms.six G (D.graph u).μ (D.graph u).σ (F u) r s t v (cap V (4^8)) (D.bandScale j))
      (bandCoeff V (armsCoeff G L) * (1+β)^4 * areas n m S D.e * (D.H + j)^4) := by
  have hd := (D.bandScale_bounds j).1
  have hd' := (D.bandScale_bounds j).2.1
  refine Majorant.mono ?_ (D.six_loss S hτ (armsCoeff_nonneg G L) β j)
  exact Arms.six_majorant (cap_pos V).le
    (D.cost_test S hτ hm hn hS hL ha hab hβ hs hrs.symm hst hrt hj.flip hl hd hd' v F h₂)
    (D.cost_test S hτ hm hn hS hL ha hab hβ hr hrs hrt hst hj hk hd hd' v F h₁)
    (D.cost_test S hτ hm hn hS hL ha hab hβ ht hst.symm hrt.symm hrs.symm hl.flip hk.flip hd hd' v F h₃)
    (D.cost_test S hτ hm hn hS hL ha hab hβ hs hst hrs.symm hrt.symm hl hj.flip hd hd' v F h₂)
    (D.cost_test S hτ hm hn hS hL ha hab hβ hr hrt hrs hst.symm hk hj hd hd' v F h₁)
    (D.cost_test S hτ hm hn hS hL ha hab hβ ht hrt.symm hst.symm hrs hk.flip hl.flip hd hd' v F h₃)

theorem exterior_test (he : Apart G D.e r s t) :
    (∫⁻ u, ‖(D.graph u).value‖ₑ ∂D.law a b β) ≤
      ENNReal.ofReal (shortCoeff V (armsCoeff G L) * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  exact D.sum_exterior S hτ hm he hrs hrt hst (armsCoeff_nonneg G L)
    (D.six_bands S hτ hm hn hS hL ha hab hβ hr hs ht hrs hrt hst hj hk hl
      (G.right D.e) (fun u => (D.graph u).F)
      (D.outside_entry he.1) (D.outside_entry he.2.1) (D.outside_entry he.2.2))

end Entangled.ContinuousGrid.WindowData
