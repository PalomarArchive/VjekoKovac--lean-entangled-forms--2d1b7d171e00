module

public import Entangled.AtomTriangleExterior
public import Entangled.GridBounds

/-!
# Real triangle data on every dyadic grid

The retained letters include the child as well as the fine cell.
All Schur and size conditions are proved for the actual grid inputs.
The norm of the original form is recovered with the factor M.
-/

@[expose] public noncomputable section
namespace Entangled.Grid.Data
open Finset Atom.Triangle

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {q : ℕ} (D : Data G q)

def triangleInput (p : Path V q) : Local G D.e D.Letter D.K 1 where
  μ := D.ρ p
  σ i a := (D.σ p i a.1).re
  F j z := (D.Z p j z).re
  size := (by norm_num : (1:ℝ) ≤ 2).trans D.two_le_K
  one := le_rfl
  nonneg := D.ρ_nonneg p
  mass := D.ρ_mass p
  mult i a := (Complex.abs_re_le_norm _).trans (D.signs.bound p i a.1)
  other j hj z := (Complex.abs_re_le_norm _).trans (D.Z_other p hj z.1 z.2)
  upper z := (Complex.abs_re_le_norm _).trans (D.Z_bound p z.1 z.2)
  row a := by
    refine le_trans (sum_le_sum fun b _ => ?_) (D.row_bound p D.e a)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (D.ρ_nonneg p _ _)
  col b := by
    refine le_trans (sum_le_sum fun a _ => ?_) (D.col_bound p D.e b)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (D.ρ_nonneg p _ _)

theorem form_triangleInput (p : Path V q) :
    form G D.σ D.m D.U p = ((D.M p * (D.triangleInput p).value : ℝ) : ℂ) :=
  D.form_real p

theorem norm_triangleInput (p : Path V q) :
    ‖form G D.σ D.m D.U p‖ = D.M p * |(D.triangleInput p).value| := by
  rw [form_triangleInput,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (D.τ_pos.le.trans (D.M_bounds p).1)]

theorem cost_triangleInput :
    D.cost = sumCost D.w D.N (fun p => D.M p * |(D.triangleInput p).value|) := by
  simp_rw [cost,D.norm_triangleInput]

theorem letter_nonempty : Nonempty D.Letter :=
  ⟨⟨⟨0, by have := D.hq; omega⟩,0⟩⟩

variable {r s t : V} (ha : Apart G D.e r s t)

def exterior (p : Path V q) : Modes.TriangleData D.Letter D.Letter D.Letter
    (V → D.Letter) D.Letter D.K (cap V 1) :=
  letI : Nonempty D.Letter := D.letter_nonempty
  (D.triangleInput p).exterior ha

theorem cost_exterior (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    D.cost = sumCost D.w D.N (fun p => D.M p * |(D.exterior ha p).trunc 1|) := by
  let : Nonempty D.Letter := D.letter_nonempty
  simp_rw [cost_triangleInput, exterior, fun p => (D.triangleInput p).exterior_eq ha hrs hrt hst]

end Entangled.Grid.Data
