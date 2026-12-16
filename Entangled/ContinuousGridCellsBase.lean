module

public import Entangled.GridCells

/-! Half-open meshes of a bounded square in the plane. -/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set

def box (n : ℕ) : Set Plane := Ico (-(n:ℝ)) n ×ˢ Ico (-(n:ℝ)) n

def project (n m : ℕ) (x : Plane) : Fin (m+1) × Fin (m+1) :=
  Grid.project m ((x.1 + (n:ℝ)) / (((2:ℕ):ℝ)*n), (x.2 + (n:ℝ)) / (((2:ℕ):ℝ)*n))

def corner (n m : ℕ) (a : Fin (m+1) × Fin (m+1)) : Plane :=
  (2 * (n:ℝ) * (Grid.corner m a).1 - n, 2 * (n:ℝ) * (Grid.corner m a).2 - n)

theorem box_measurable (n : ℕ) : MeasurableSet (box n) :=
  measurableSet_Ico.prod measurableSet_Ico

instance box_finite (n : ℕ) : IsFiniteMeasure (volume.restrict (box n)) := by
  constructor
  rw [Measure.restrict_apply_univ, box, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem project_measurable (n m : ℕ) : Measurable (project n m) :=
  (Grid.project_measurable m).comp (show Measurable
    (fun x : Plane ↦ ((x.1 + (n:ℝ)) / (2*n), (x.2 + (n:ℝ)) / (2*n))) by fun_prop)

end Entangled.ContinuousGrid
