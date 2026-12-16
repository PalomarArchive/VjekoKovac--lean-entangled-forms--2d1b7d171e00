module

public import Entangled.Common
public import Entangled.Interval

@[expose] public section

/-! The tree of Section 1.1. The newest digit vector is at the head of the list. -/
noncomputable section
namespace Entangled
open MeasureTheory
open scoped ENNReal
abbrev Digit (V : Type) (q : ℕ) := V → Fin q
abbrev Path (V : Type) (q : ℕ) := List (Digit V q)
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

structure Law (G : Graph V E) (w : Path V q → Digit V q → ℝ) : Prop where
  nonneg : ∀ t d, 0 ≤ w t d
  prob : ∀ t, ∑ d, w t d = 1
  pair : ∀ t e (k : Fin q × Fin q),
    (∑ d, if (d (G.left e), d (G.right e)) = k then w t d else 0) = 1 / (q : ℝ)^2

def width : Path V q → ℝ
  | [] => 1
  | _ :: t => width t / q

def base : Path V q → V → ℝ
  | [], _ => 0
  | d :: t, i => base t i + ((d i).val : ℝ) * (width t / q)

def boxMeasure (t : Path V q) : Measure (V → ℝ) :=
  Measure.pi (fun i => cell (base t i) (width t))

def square : Measure Plane := (cell 0 1).prod (cell 0 1)

def generation (w : Path V q → Digit V q → ℝ) : ℕ → Path V q → Measure (V → ℝ)
  | 0, t => boxMeasure t
  | n+1, t => ∑ d, ENNReal.ofReal (w t d) • generation w n (d :: t)

omit [Fintype V] [DecidableEq V] in
theorem width_pos (t : Path V q) (hq : 2 ≤ q) : 0 < width t := by
  induction t with
  | nil => simp [width]
  | cons d t ih => rw [width]; exact div_pos ih (by positivity)

end Entangled
