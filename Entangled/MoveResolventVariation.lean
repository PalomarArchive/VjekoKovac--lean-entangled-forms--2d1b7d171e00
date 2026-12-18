module

public import Entangled.MoveResolventModel

/-!
# Resolvent velocity and mixed velocity in §4.3

Each term has only one differentiated weight. The additional measure
direction can occur at either endpoint or in an ordinary column.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix
open scoped Matrix.Norms.Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable (l : ℝ) (S : Matrix I J ℝ) (C : Matrix I K ℝ)

def velocity (α : I → ℝ) (β : J → ℝ) :=
  let W := optimizer l S C;
  -(hsDot W (normal l S α β * W))

def mixedVelocity (α : I → ℝ) (β : J → ℝ) (z : I → ℝ) (v : J → ℝ) (d : K → ℝ) :=
  let W := optimizer l S C
  let V := moveDual l S C z v
  hsDot W (insertion l S (α*z) (β*v) * W) -
   2 * hsDot V (normal l S α β * W) - hsDot (W * diagonal d) (normal l S α β * W)

variable {a : ℝ → I → ℝ} {b : ℝ → J → ℝ} {α : I → ℝ} {β : J → ℝ}
    (h : small l S) (ht : small l Sᵀ)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (α i) 0)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (β j) 0)
    (ha₀ : a 0 = 1) (hb₀ : b 0 = 1)

include h ht ha hb ha₀ hb₀

omit [DecidableEq K] in
theorem value_deriv :
    HasDerivAt (fun t => value l S C (a t) (b t)) (velocity l S C α β) 0 := by
  have hu : IsUnit (normal l S (a 0) (b 0)) := by rw [ha₀,hb₀]; exact unit_normal l S ht
  have hd := motion_deriv (d_normal l S ha hb) hu (normal_symm _ _ _ _) (Sᵀ * C)
  rw [ha₀, hb₀, opt l S C h ht] at hd
  exact hd

theorem first_deriv (z : I → ℝ) (v : J → ℝ) (d : K → ℝ) :
    HasDerivAt (fun t => first l S C (a t) (b t) z v d)
      (mixedVelocity l S C α β z v d) 0 := by
  have hu : IsUnit (normal l S (a 0) (b 0)) := by rw [ha₀,hb₀]; exact unit_normal l S ht
  have hd := mixed_deriv (d_normal l S ha hb) hu (normal_symm _ _ _ _)
    (d_insertion l S (a := fun t => a t * z) (b := fun t => b t * v)
      (α := α*z) (β := β*v)
      (fun i => (ha i).mul_const (z i)) (fun j => (hb j).mul_const (v j)))
    (insertion_symm _ _ _ _) (Sᵀ * C) (Sᵀ * (diagonal z * C)) (diagonal d)
  dsimp only at hd
  rw [ha₀, hb₀, one_mul, one_mul, opt l S C h ht, adjoint l S C z v ht] at hd
  exact hd

end Entangled.Spectral.MoveDual
