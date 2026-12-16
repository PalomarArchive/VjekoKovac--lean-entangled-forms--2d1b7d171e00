module

public import Entangled.Boxes

/-! Half-open equal-mesh grids on the unit square. -/

@[expose] public noncomputable section
namespace Entangled.Grid

/-- Zero-based cell index, clamped outside the unit interval. -/
def tag (m : ℕ) (x : ℝ) : Fin (m+1) :=
  ⟨min ⌊((m : ℝ) + 1) * x⌋₊ m, Nat.lt_succ_of_le (min_le_right _ _)⟩

def project (m : ℕ) (x : Plane) : Fin (m+1) × Fin (m+1) :=
  (tag m x.1, tag m x.2)

def corner (m : ℕ) (a : Fin (m+1) × Fin (m+1)) : Plane :=
  ((a.1.val : ℝ) / ((m : ℝ) + 1), (a.2.val : ℝ) / ((m : ℝ) + 1))

end Entangled.Grid
