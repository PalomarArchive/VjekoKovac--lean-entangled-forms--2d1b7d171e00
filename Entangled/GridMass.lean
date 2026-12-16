module

public import Entangled.GridLocal
public import Entangled.RowSum

/-!
# Grid coefficients and consistency

The coefficients in the finite formula are computable from interval
endpoints by real arithmetic, min and max. Refinement preserves each
individual distribution and each joint distribution along an edge.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} {q : ℕ}

/-- The intersection length divided by the width of the box. -/
def overlap (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) : ℝ :=
  max (min ((b.val + 1 : ℝ) / ((m : ℝ) + 1)) (base t i + width t) -
    max ((b.val : ℝ) / ((m : ℝ) + 1)) (base t i)) 0 / width t

theorem mass_eq (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) :
    mass m t i b = overlap m t i b := by
  have he : tag m ⁻¹' {b} ∩ Ico (base t i) (base t i + width t) =
      Ico ((b.val : ℝ) / ((m : ℝ) + 1)) ((b.val + 1 : ℝ) / ((m : ℝ) + 1)) ∩
        Ico (base t i) (base t i + width t) := by
    rw [← tag_cell, inter_assoc, inter_eq_right.mpr (interval_inside_unit hq t i)]
  rw [mass, measureReal_def, cell, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply ((tag_measurable m) (measurableSet_singleton b)), he, Ico_inter_Ico,
    Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (width_pos t hq).le),
    ENNReal.toReal_ofReal', overlap, div_eq_mul_inv _ (width t), mul_comm]

theorem mass_nonneg (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) :
    0 ≤ mass m t i b := ENNReal.toReal_nonneg

theorem mass_root (m : ℕ) (i : V) (b : Fin (m+1)) :
    mass m ([] : Path V q) i b = ((m:ℝ) + 1)⁻¹ := by
  rw [mass, base, width, measureReal_def, tag_mass, ENNReal.toReal_ofReal (by positivity)]

theorem mass_sum (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) :
    ∑ b, mass m t i b = 1 := by
  let μ := cell (base t i) (width t)
  have : IsProbabilityMeasure μ := cell_probability _ (width_pos t hq)
  have he (b : Fin (m+1)) : (μ.map (tag m)).real {b} = mass m t i b := by
    rw [measureReal_def, Measure.map_apply (tag_measurable m) (measurableSet_singleton b)]
    rfl
  have hp : IsProbabilityMeasure (μ.map (tag m)) :=
    (Measure.isProbabilityMeasure_map_iff (tag_measurable m).aemeasurable).mpr ‹IsProbabilityMeasure μ›
  simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one, he] using
    (integral_fintype (μ := μ.map (tag m)) (integrable_const (1:ℝ))).symm

theorem mass_digit (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) (d : Digit V q) :
    mass m (d::t) i b = mass m ((fun _ => d i)::t) i b := rfl

theorem mass_refine (hq : 2 ≤ q) (m : ℕ) (t : Path V q) (i : V) (b : Fin (m+1)) :
    (∑ l : Fin q, (q:ℝ)⁻¹ * mass m ((fun _ => l)::t) i b) = mass m t i b := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hh : 0 < width t / q := div_pos (width_pos t hq) hq'
  have h := cell_split (base t i) (width_pos t hq) hq _ ((tag_measurable m) (measurableSet_singleton b))
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  · rw [← Finset.mul_sum, ← div_eq_inv_mul, div_eq_iff hq'.ne', mul_comm]
    exact hr
  · intro l _
    have := cell_probability (base t i + (l.val:ℝ) * (width t / q)) hh
    exact measure_ne_top _ _

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {p : Path V q → Digit V q → ℝ} {i j : V}

theorem mass_pair (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (m : ℕ) (t : Path V q) (b c : Fin (m+1)) :
    (∑ d, p t d * (mass m (d::t) i b * mass m (d::t) j c)) = mass m t i b * mass m t j c := by
  let f (k l : Fin q) := mass m ((fun _ => k)::t) i b * mass m ((fun _ => l)::t) j c
  change (∑ d, p t d * f (d i) (d j)) = _
  rw [row_pair_average G p hp i j hij t f]
  have h (l : Fin q) : ∑ k, (q:ℝ)⁻¹ * f k l =
      mass m t i b * mass m ((fun _ => l)::t) j c := by
    simp only [f, ← mul_assoc, ← Finset.sum_mul, mass_refine hq]
  simp_rw [h, mul_left_comm (q:ℝ)⁻¹ (mass m t i b)]
  rw [← Finset.mul_sum, mass_refine hq]

/-- At every depth the expected mass of each prescribed pair of grid
labels equals its area on the unit square. -/
theorem mass_level (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (m n : ℕ) (b c : Fin (m+1)) :
    level p n [] (fun t => mass m t i b * mass m t j c) = ((m:ℝ) + 1)⁻¹ ^ 2 := by
  induction n with
  | zero => rw [level, mass_root, mass_root, sq]
  | succ n ih =>
    rw [level_last]
    simp_rw [mass_pair hq hp hij]
    exact ih

section Aligned
omit [Fintype V] [DecidableEq V] in
theorem width_formula (t : Path V q) : width t = ((q:ℝ)^t.length)⁻¹ := by
  induction t with
  | nil => simp [width]
  | cons d t ih => rw [width, ih, List.length_cons, pow_succ, mul_inv, div_eq_mul_inv]

/-- Index of a box along one coordinate, reading the oldest digit first. -/
def boxIndex (i : V) : Path V q → ℕ
  | [] => 0
  | d :: t => boxIndex i t * q + (d i).val

omit [Fintype V] [DecidableEq V] in
theorem base_formula (hq : 2 ≤ q) (t : Path V q) (i : V) :
    base t i = (boxIndex i t : ℝ) / (q:ℝ)^t.length := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  induction t with
  | nil => simp [base, boxIndex]
  | cons d t ih =>
    rw [base, ih, width_formula, boxIndex, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_mul]
    field_simp

private theorem intersection_units (z s r : ℕ) (T : ℝ) (hT : 0 < T) (hr : 0 < r) :
    max (min ((z+1:ℝ)/T) ((s:ℝ)/T + r/T) - max ((z:ℝ)/T) (s/T)) 0 / (r/T) =
      if s ≤ z ∧ z < s+r then (r:ℝ)⁻¹ else 0 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [← add_div]
  split
  · next h =>
      have h₁ : (s:ℝ)/T ≤ z/T := div_le_div_of_nonneg_right (by exact_mod_cast h.1) hT.le
      have h₂ : (z+1:ℝ)/T ≤ (s+r:ℝ)/T :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show z+1 ≤ s+r from h.2)) hT.le
      rw [min_eq_left h₂, max_eq_left h₁, ← sub_div, add_sub_cancel_left,
        max_eq_left (by positivity)]
      field_simp
  · next h =>
      have hzero : min ((z+1:ℝ)/T) ((s+r:ℝ)/T) ≤ max ((z:ℝ)/T) (s/T) := by
        rcases lt_or_ge z s with hz | hz
        · exact (min_le_left _ _).trans ((div_le_div_of_nonneg_right
            (by exact_mod_cast (show z+1 ≤ s from hz)) hT.le).trans (le_max_right _ _))
        · have hz' : s+r ≤ z := by omega
          exact (min_le_right _ _).trans ((div_le_div_of_nonneg_right
            (by exact_mod_cast hz') hT.le).trans (le_max_left _ _))
      rw [max_eq_right (sub_nonpos.mpr hzero), zero_div]

omit [Fintype V] [DecidableEq V] in
/-- For the mesh in the restricted estimate only an integer comparison
and a reciprocal are needed. All active labels in a cell have equal mass. -/
theorem mass_aligned (hq : 2 ≤ q) (k : ℕ) (t : Path V q) (ht : t.length ≤ k)
    (i : V) (b : Fin (q^k - 1 + 1)) :
    mass (q^k-1) t i b =
      let r := q^(k-t.length)
      let s := boxIndex i t * r
      if s ≤ b.val ∧ b.val < s + r then (r:ℝ)⁻¹ else 0 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he : (((q^k-1:ℕ):ℝ) + 1) = (q:ℝ)^k := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Nat.sub_add_cancel (Nat.one_le_pow k q (by omega)), Nat.cast_pow]
  have hpow : (q:ℝ)^k = (q:ℝ)^t.length * (q:ℝ)^(k-t.length) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  have hw : width t = ((q^(k-t.length) : ℕ):ℝ) / (q:ℝ)^k := by
    rw [width_formula, Nat.cast_pow, hpow]
    field_simp
  have hb : base t i = ((boxIndex i t * q^(k-t.length) : ℕ):ℝ) / (q:ℝ)^k := by
    rw [base_formula hq, Nat.cast_mul, Nat.cast_pow, hpow]
    field_simp
  rw [mass_eq hq, overlap, he, hw, hb]
  exact intersection_units _ _ _ _ (by positivity) (pow_pos (by omega) _)

end Aligned
end Entangled.Grid
