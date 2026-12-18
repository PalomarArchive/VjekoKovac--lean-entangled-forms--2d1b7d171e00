module

public import Entangled.MoveEdge
public import Entangled.MoveFactor

/-!
# Gaussian reference measures for weight differentiation

The insertion is fixed at the base point of the path. Set it to one
on the other factors of a product column.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Set ContinuousGrid

variable {V : Type} {t : ℝ}

def gridSlice (n m : ℕ) (α p : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (ht : 0 < t) (i : V) (insert : Bool) :
    Slice (fun l => enlargedMass n m t (p l)) i (4^8) where
  μ := varianceMass n m α t p i
  z x := if insert then cellDirection (cellMeasure n m x) (α i) t (p i) else 1
  nonneg := varianceMass_nonneg n m hα ht p i
  pos := by positivity
  base := varianceMass_le_enlarged n m hα ht p i
  moment x := by
    cases insert
    · simpa using varianceMass_le_enlarged n m hα ht p i x
    simp only [ite_true]
    have h := gaussianCell_direction_sq_grid n m (hα i).1 (hα i).2 ht (p i) x
    rw [add_mul, one_mul, mul_comm (_ ^ 2)] at h
    exact (le_add_of_nonneg_left (varianceMass_nonneg n m hα ht p i x)).trans h

end Entangled.Motion
