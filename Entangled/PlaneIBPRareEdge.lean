module

public import Entangled.PlaneRareModel
public import Entangled.PlaneRowOriginal

/-!
# Single-edge identifications for the resolvent

The distinguished input is divided by K only in the auxiliary
trace-log estimate. Every ordinary entry keeps its original table.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)
    {rev : Bool} (fit : A.Fits D rev)

theorem raw_bound (hf : ∀ i ∈ A.s, ∃ U : IncidentBlock G A.r Unit,
    U.other () = i ∧ A.F i = U.raw D.U ()) (i : V) (hi : i ∈ A.s) (x y : Fin (m+2)) :
    |A.F i x y| ≤ 1 := by
  obtain ⟨U, _, he⟩ := hf i hi
  rw [he]
  exact U.raw_bound D.unit () x y

def specialBlock : IncidentBlock G A.r Unit where
  edge := ⟨fun _ => D.e, fun _ _ _ => Subsingleton.elim _ _⟩
  incident := by
    intro _
    change G.left D.e = A.r ∨ G.right D.e = A.r
    rw [fit.row]
    cases rev <;> simp

include fit

theorem special_edge : (A.specialBlock D fit).edge () = D.e := rfl

theorem special_other : (A.specialBlock D fit).other () = A.a := by
  simp only [IncidentBlock.other, A.special_edge D fit, fit.row, fit.col]
  cases rev
  · exact ite_eq_left (show G.left D.e = A.r from fit.row.symm)
  · exact ite_eq_right (show G.left D.e ≠ A.r by rw [fit.row]; exact G.distinct D.e)

theorem special_scaled (u : Parameter V) (X : V → Fin (m+2) → ℝ) :
    Atom.matrixOf (X A.r) (X A.a) ((A.specialBlock D fit).kernel (D.weights u) D.K ()) =
      D.K⁻¹ • (D.weights u).pathOp rev X := by
  ext x y
  simp only [IncidentBlock.kernel, A.special_edge D fit, fit.row, fit.col,
    Atom.matrixOf, Matrix.of_apply, ShiftWeights.pathOp, ShiftWeights.pathOriented,
    Matrix.smul_apply, smul_eq_mul]
  cases rev
  · erw [ite_eq_left (show G.left D.e = A.r from fit.row.symm)]
    simp [ShiftWeights.pathKernel, ShiftWeights.boundedAt, div_eq_mul_inv]
    ring
  · erw [ite_eq_right (show G.left D.e ≠ A.r by rw [fit.row]; exact G.distinct D.e)]
    simp [Function.swap, ShiftWeights.pathKernel, ShiftWeights.boundedAt, div_eq_mul_inv]
    ring

theorem ordinary_kernel (i : V) (hi : i ∈ A.s) (U : IncidentBlock G A.r Unit)
    (hu : U.other () = i) (u : Parameter V) :
    U.kernel (D.weights u) D.K () = U.raw D.U () := by
  have he : U.edge () ≠ D.e := by
    intro h
    apply A.ordinary_ne_exceptional hi
    rw [← hu, ← A.special_other D fit]
    classical
    exact congrArg (fun e => if G.left e = A.r then G.right e else G.left e) h
  funext x y
  unfold IncidentBlock.kernel IncidentBlock.raw
  split <;> simp only [Function.swap, ShiftWeights.boundedAt, ShiftWeights.F, Atom.change,
    ite_eq_right he, mul_one]

variable [DecidableEq V]

theorem special_functional (δ : ℝ) (u : Parameter V) :
    D.starFunctional (A.specialBlock D fit) δ (D.data (WindowData.basePoint L u)) =
      fun X => potential δ (D.K⁻¹ • (D.weights u).pathOp rev X) := by
  have hk : D.starKernel (A.specialBlock D fit) (D.data (WindowData.basePoint L u)) =
      (A.specialBlock D fit).kernel (D.weights u) D.K :=
    D.starKernel_data (A.specialBlock D fit) (positiveScale_pos u.1) _
  rw [D.single_functional, A.special_other D fit, hk]
  exact funext fun X => congrArg (potential δ) (A.special_scaled D fit u X)

end Entangled.ContinuousGrid.RareStar
