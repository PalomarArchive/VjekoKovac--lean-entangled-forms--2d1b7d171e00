module

public import Entangled.AtomTriangleData

/-!
# Orienting the two triangle sides for a vertex estimate

Reading a side from its other end transposes the matrix, including its
two square-root masses. The full Hessian is written here independently
of the proofs of the bounds on the triangle data.
-/

@[expose] public noncomputable section
namespace Entangled
open Matrix Finset Spectral Atom.Triangle

variable {V E X : Type} [DecidableEq V] [Fintype E] (G : Graph V E)
    (μ σ : V → X → ℝ) (F : E → X × X → ℝ) {r s : V}

theorem Atom.Triangle.mat_transpose (hne : r ≠ s) :
    (mat G μ F r s)ᵀ = mat G μ F s r := by
  ext x y
  have he : link G F r s y x = link G F s r x y := by
    refine prod_congr rfl fun e _ => ?_
    by_cases h : touch G r e ∧ touch G s e
    · rw [side, side, ite_eq_left h, ite_eq_left (And.intro h.2 h.1)]
      rcases ends G hne e h.1 h.2 with ⟨hl,hr⟩|⟨hl,hr⟩
      · simp [hl,hne]
      · simp [hl,hne.symm]
    · simp [side, h, show ¬ (touch G s e ∧ touch G r e) by tauto]
  simp only [mat, Atom.matrixOf, transpose_apply, Matrix.of_apply, he]
  ring

variable [Fintype V] [Fintype X] [DecidableEq X]

/-- The Hessian charge for a fixed choice of left and right triangle
sides. All the unused exterior coordinates are still present. -/
def ContinuousGrid.Arms.cost (r s t v : V) (δ : ℝ) :=
  rowHessian δ (fromCols
    (Modes.attach (fun x a => Real.sqrt (leftMass μ r s t v x) * leftPart G F r s t v x a)
      (mat G μ F r s))
    (Modes.attach (fun y a => Real.sqrt (ρ μ r s t v y) * rightPart G F r s t v y a)
      (mat G μ F r t))) (diagonal (σ r))

end Entangled
