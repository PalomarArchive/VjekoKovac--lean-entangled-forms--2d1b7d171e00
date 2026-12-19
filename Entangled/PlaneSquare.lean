module

public import Entangled.PlaneRowSingle
public import Entangled.PlaneRowAssign

/-!
# Opening the off-diagonal square in cell coordinates

The first block has a single arm. The other block allows any finite
number of arms, including none. The row mass occurs twice before the
outer square, as two square roots.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Finset Matrix Real

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {μ η : X → ℝ} {ν : J → X → ℝ}

theorem arm_square (hm : ∀ x, 0 ≤ μ x) (he : ∀ z, 0 ≤ η z) (hn : ∀ j y, 0 ≤ ν j y)
    (d : X → ℝ) (U : X → X → ℝ) (F : J → X → X → ℝ) :
    energy ((Atom.matrixOf μ η U)ᵀ * diagonal d * massBlock μ ν F) =
      ∑ z, ∑ y : J → X, η z * (∏ j, ν j (y j)) *
        (∑ x, μ x * d x * U x z * ∏ j, F j x (y j))^2 := by
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  have h : ((Atom.matrixOf μ η U)ᵀ * diagonal d * massBlock μ ν F) z y =
      (√(η z) * ∏ j, √(ν j (y j))) * ∑ x, μ x * d x * U x z * ∏ j, F j x (y j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]
    simp only [Atom.matrixOf, massBlock, Matrix.of_apply]
    linear_combination
      U x z * √(η z) * d x * (∏ j, F j x (y j)) * (∏ j, √(ν j (y j))) * sq_sqrt (hm x)
  rw [h, mul_pow, mul_pow, sq_sqrt (he z), ← prod_pow]
  simp only [sq_sqrt (hn _ _)]

theorem arm_relabel (μ η d : X → ℝ) (ν : J → X → ℝ)
    (U : X → X → ℝ) (F : J → X → X → ℝ) :
    energy ((massBlock μ (fun _ : Unit => η) (fun _ => U))ᵀ * diagonal d * massBlock μ ν F) =
      energy ((Atom.matrixOf μ η U)ᵀ * diagonal d * massBlock μ ν F) := by
  refine Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun k => sum_congr rfl fun y _ => ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, transpose_apply, massBlock,
    Atom.matrixOf, Matrix.of_apply, Fintype.prod_unique]
  rfl

end Entangled.Spectral

namespace Entangled.ContinuousGrid.IncidentBlock

variable {V E I : Type} [Fintype E] {G : Graph V E} {r : V}
    (A : IncidentBlock G r I) (i : I)

def rest : IncidentBlock G r {j : I // j ≠ i} where
  edge := (Function.Embedding.subtype _).trans A.edge
  incident j := A.incident j.val

theorem rest_disjoint (k : Unit) (j : {j : I // j ≠ i}) :
    (A.single i).other k ≠ (A.rest i).other j :=
  fun h => j.property (A.other_injective h.symm)

theorem rest_unmarked (e : E) (hi : A.edge i = e) : (A.rest i).mark e = none := by
  cases h : (A.rest i).mark e with
  | none => rfl
  | some j => exact False.elim (j.property (A.edge.injective
      ((((A.rest i).mark_eq_some e j).mp h).trans hi.symm)))

end Entangled.ContinuousGrid.IncidentBlock
