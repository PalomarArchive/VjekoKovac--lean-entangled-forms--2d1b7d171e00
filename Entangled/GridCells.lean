module

public import Entangled.GridCellsBase
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Mesh rectangles, their masses and pointwise approximation

The endpoint convention is the same at every mesh, including the root.
On the unit interval the clamp in `tag` leaves the floor unchanged.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem tag_measurable (m : ℕ) : Measurable (tag m) := by
  let clip (n : ℕ) : Fin (m+1) := ⟨min n m, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hm : Measurable (fun x : ℝ ↦ ((m : ℝ) + 1)*x) := measurable_const.mul measurable_id
  exact (measurable_of_countable clip).comp hm.nat_floor

theorem project_measurable (m : ℕ) : Measurable (project m) :=
  ((tag_measurable m).comp measurable_fst).prodMk ((tag_measurable m).comp measurable_snd)

theorem tag_eq_iff (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (i : Fin (m+1)) :
    tag m x = i ↔ x ∈ Ico ((i.val : ℝ) / ((m : ℝ) + 1)) ((i.val + 1 : ℝ) / ((m : ℝ) + 1)) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have h₀ : 0 ≤ ((m : ℝ) + 1)*x := mul_nonneg hm.le hx.1
  have h₁ : ⌊((m : ℝ) + 1)*x⌋₊ < m+1 := by
    rw [Nat.floor_lt h₀, Nat.cast_add, Nat.cast_one]
    exact mul_lt_of_lt_one_right hm hx.2
  rw [Fin.ext_iff]
  change min ⌊((m : ℝ) + 1)*x⌋₊ m = i.val ↔ _
  rw [min_eq_left (Nat.le_of_lt_succ h₁), Nat.floor_eq_iff h₀, Set.mem_Ico,
    div_le_iff₀ hm, lt_div_iff₀ hm, mul_comm x]

theorem tag_cell (m : ℕ) (i : Fin (m+1)) :
    tag m ⁻¹' {i} ∩ Ico (0 : ℝ) 1 =
      Ico ((i.val : ℝ) / ((m : ℝ) + 1)) ((i.val + 1 : ℝ) / ((m : ℝ) + 1)) := by
  ext x
  constructor
  · intro hx
    exact (tag_eq_iff m hx.2 i).mp hx.1
  · intro hx
    have hu : (i.val + 1 : ℝ) ≤ (m : ℝ) + 1 := by
      exact_mod_cast (show i.val + 1 ≤ m + 1 from i.isLt)
    have h : x ∈ Ico (0 : ℝ) 1 := Ico_subset_Ico (by positivity)
      ((div_le_one (by positivity : 0 < (m : ℝ)+1)).mpr hu) hx
    exact ⟨(tag_eq_iff m h i).mpr hx, h⟩

theorem tag_mass (m : ℕ) (i : Fin (m+1)) :
    cell 0 1 (tag m ⁻¹' {i}) = ENNReal.ofReal ((m : ℝ) + 1)⁻¹ := by
  rw [cell_unit, Measure.restrict_apply ((tag_measurable m) (measurableSet_singleton i)),
    tag_cell, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div]

theorem project_mass (m : ℕ) (a : Fin (m+1) × Fin (m+1)) :
    (square.map (project m)).real {a} = ((m : ℝ)+1)⁻¹ ^ 2 := by
  have he : project m ⁻¹' {a} = (tag m ⁻¹' {a.1}) ×ˢ (tag m ⁻¹' {a.2}) := by
    ext x; simp [project, Prod.ext_iff]
  have := cell_probability 0 zero_lt_one
  rw [measureReal_def, Measure.map_apply (project_measurable m) (measurableSet_singleton _),
    he, square, Measure.prod_prod, tag_mass, tag_mass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), sq]

/-- At every mesh the left endpoint is within the mesh width of x. -/
theorem tag_error (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    x - ((m : ℝ)+1)⁻¹ ≤ ((tag m x).val : ℝ) / ((m : ℝ)+1) ∧
    ((tag m x).val : ℝ) / ((m : ℝ)+1) ≤ x := by
  have h := (tag_eq_iff m hx (tag m x)).mp rfl
  refine ⟨?_, h.1⟩
  have h' := h.2
  rw [add_div, one_div] at h'
  linarith

theorem tag_tendsto {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ ((tag (q^n-1) x).val : ℝ) / (((q^n-1 : ℕ) : ℝ)+1))
      atTop (𝓝 x) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have he (n : ℕ) : ((q^n-1 : ℕ) : ℝ) + 1 = (q : ℝ)^n := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      Nat.sub_add_cancel (Nat.one_le_pow n q (by omega)), Nat.cast_pow]
  have hz : Tendsto (fun n : ℕ ↦ (((q^n-1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simp_rw [he]
    exact (tendsto_pow_atTop_atTop_of_one_lt hq').inv_tendsto_atTop
  have hleft := (tendsto_const_nhds (x := x)).sub hz
  rw [sub_zero] at hleft
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hleft tendsto_const_nhds
    (fun n ↦ (tag_error (q^n-1) hx).1) (fun n ↦ (tag_error (q^n-1) hx).2)

theorem corner_tendsto {q : ℕ} (hq : 2 ≤ q) :
    ∀ᵐ x ∂square, Tendsto (fun n : ℕ ↦ corner (q^n-1) (project (q^n-1) x)) atTop (𝓝 x) := by
  rw [square, cell_unit, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with x hx
  exact (tag_tendsto hq hx.1).prodMk_nhds (tag_tendsto hq hx.2)

end Entangled.Grid
