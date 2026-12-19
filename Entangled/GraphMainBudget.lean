module

public import Entangled.GraphMainSingle
public import Entangled.GraphMajorant
public import Entangled.WindowVertex

/-!
# Integrated price of the first Hessian for the large modes

The square of the row Gram comparison constant is independent of every
cell, window and regularization. The two incident groups remain fixed
throughout integration over the window.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Finset Matrix Spectral Atom.Triangle MeasureTheory

variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {a b β δ : ℝ}

def mainCoeff (G : Graph V E) (L : Forms V) := (cap V (4^8))^2 * rowCoeff G L

theorem mainCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ mainCoeff G L :=
  mul_nonneg (sq_nonneg _) (rowCoeff_nonneg G L)

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β) (hs : s ∈ P)

include hτ hm hn hS hL ha hab hβ hs

theorem main_join_majorant [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : IncidentBlock G s I) (C : IncidentBlock G s J) (i : I) (j : J)
    (hdisj : ∀ k l, A.other k ≠ C.other l) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    Majorant (D.law a b β) (fun u => (cap V (4^8))^2 * rowHessian δ
      ((A.op (D.weights u) (fun _ => 2) D.K).fromCols (C.op (D.weights u) (fun _ => 2) D.K))
      (diagonal ((D.graph u).σ s)))
      (mainCoeff G L * (1+β)^4 * areas n m S D.e * (D.H + Real.log (2/δ))^4) := by
  have hh := D.join_hessian_integral A C S hτ hm hn hS hL ha hab hβ hs hd hd' i j hdisj
  have hi := (Majorant.of_diagonal hh).mono (D.log_row_test_bound S hτ hm hβ hd hd')
  unfold mainCoeff
  rw [mul_assoc ((cap V (4^8))^2), mul_assoc ((cap V (4^8))^2), mul_assoc ((cap V (4^8))^2)]
  exact hi.mul (sq_nonneg _)

end Entangled.ContinuousGrid.WindowData
