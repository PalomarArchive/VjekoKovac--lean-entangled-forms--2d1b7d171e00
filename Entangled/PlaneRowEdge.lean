module

public import Entangled.MoveTraceStar

/-!
# Single-edge matrix for the row and column heat identities

This version keeps the column type D itself. It therefore agrees
definitionally with the normalized matrix in the Schur estimates.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (R : Reference V D) {t : ℝ} {p : V → ℝ} {r i : V}

theorem trace_edge (ht : 0 < t) (hm : ∀ i x, 0 < R.mass t p i x) (hi : i ≠ r)
    (F : D → D → ℝ) :
    R.TraceBlock t p r (fun X => Atom.matrixOf (X r) (X i) F)
      (fun j y => if i = j then R.Z t p i y else 0) := by
  have hc (j : V) (x : D) : ContDiffAt ℝ 2
      (fun X : V → D → ℝ => Real.sqrt (X j x)) (R.mass t p) :=
    ContDiffAt.sqrt (by fun_prop) (hm j x).ne'
  constructor
  · intro x y
    exact ((hc r x).mul contDiffAt_const).mul (hc i y)
  · intro s x y
    simp only [Atom.matrixOf, Matrix.of_apply, R.mass_line ht, ite_eq_right hi, ite_true,
      mul_zero, add_zero, mul_one, Real.sqrt_mul (hm _ _).le]
    ring
  · intro j hj s x y
    simp only [Atom.matrixOf, Matrix.of_apply, R.mass_line ht, ite_eq_right (Ne.symm hj),
      mul_zero, add_zero, mul_one, Real.sqrt_mul (hm _ _).le]
    ring

end Entangled.ContinuousGrid.Reference
