module

public import Entangled.PlaneReindex

/-!
# Separating one edge from a row square

This is a finite reindexing at a fixed point of the scale window.
The remaining indices form the complement of the chosen edge. The
identity includes the case of one edge, when the complement is empty.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Finset

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (μ d : X → ℝ) (ν : I → X → ℝ) (F : I → X → X → ℝ)

def rowSum :=
  ∑ y : I → X, (∏ j, ν j (y j)) * (∑ x, μ x * d x * ∏ j, F j x (y j))^2

theorem rowSum_peel (i : I) :
    rowSum μ d ν F =
      ∑ z : X, ∑ y : ({j : I // j ≠ i} → X), ν i z * (∏ j, ν j.val (y j)) *
        (∑ x, μ x * d x * F i x z * ∏ j, F j.val x (y j))^2 := by
  rw [rowSum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.funSplitAt i X) _ _ fun y => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => ν j (y j)) i]
  refine congrArg (_ * ·) (congrArg (· ^ 2) (sum_congr rfl fun x _ => ?_))
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => F j x (y j)) i, ← mul_assoc]
  rfl

theorem rowSum_single (i : I) (h : ∀ j, j = i) :
    rowSum μ d ν F = ∑ z : X, ν i z * (∑ x, μ x * d x * F i x z)^2 := by
  let : IsEmpty {j : I // j ≠ i} := ⟨fun j => j.property (h _)⟩
  rw [rowSum_peel μ d ν F i]
  simp

end Entangled.ContinuousGrid
