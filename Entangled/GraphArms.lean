module

public import Entangled.GraphArmsOrder
public import Entangled.GraphMajorant
public import Entangled.WindowVertex

/-!
# An integrated upper bound for every triangle star

The two-block test from §6.2 uses only the actual incident coordinates.
The row Gram comparison accounts for the two sets of unused coordinates
without requiring a measurable choice of singular vectors.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Atom.Triangle Spectral Matrix Arms

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

def armsCoeff (G : Graph V E) (L : Forms V) := (cap V (4^8))^2 * rowCoeff G L

theorem armsCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ armsCoeff G L :=
  mul_nonneg (sq_nonneg _) (rowCoeff_nonneg G L)

variable [Nonempty E]
    {G : Graph V E} {r s t : V} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β δ : ℝ}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hr : r ∈ P)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (h₁ : Joined G r s) (h₂ : Joined G r t) (hd : 0 < δ) (hd' : δ ≤ 1/2)

include hτ hm hn hS hL ha hab hβ hr hrs hrt hst h₁ h₂ hd hd'

set_option synthInstance.maxSize 512 in
theorem cost_test (v : V) (F : Parameter V → E → Fin (m+2) × Fin (m+2) → ℝ)
    (hF : ∀ u f, touch G r f → ∀ x y, F u f (x,y) = (D.weights u).boundedAt D.K f x y) :
    Majorant (D.law a b β)
      (fun u => Arms.cost G (D.graph u).μ (D.graph u).σ (F u) r s t v δ)
      (armsCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + Real.log (2/δ))^4) := by
  classical
  have h := D.join_hessian_integral (Arms.block h₁ t (onLeft G r v))
    (Arms.block h₂ s (onRight G r v)) S hτ hm hn hS hL ha hab hβ hr hd hd' none none
    (Arms.disjoint hrs hrt hst h₁ h₂ v)
  have hc := (Majorant.of_diagonal h).mono (D.log_row_test_bound S hτ hm hβ hd hd')
  refine ((hc.mul (sq_nonneg (cap V (4^8)))).le ?_).mono ?_
  · exact fun u => D.cost_bound u hrs hrt h₁ h₂ v (F u) (hF u) hd
  · exact le_of_eq (by unfold armsCoeff; ring)

end Entangled.ContinuousGrid.WindowData
