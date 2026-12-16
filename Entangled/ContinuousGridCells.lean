module

public import Entangled.ContinuousGridCellsBase

/-!
# Rescaling finite meshes to the continuous center plane

The affine map sends each half-open interval of length 2n to the unit
interval. The normalized mesh thus has physical spacing 2n/(m+1).
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Filter
open scoped ENNReal Topology

private def rescale (n : ℕ) (x : ℝ) : ℝ := (x + (n:ℝ)) / (2*n)

private theorem rescale_mem (n : ℕ) (hn : 0 < n) (x a b : ℝ) :
    rescale n x ∈ Ico a b ↔ x ∈ Ico (2*(n:ℝ)*a-n) (2*(n:ℝ)*b-n) := by
  have hn' : 0 < 2*(n:ℝ) := by positivity
  rw [mem_Ico, mem_Ico, rescale, le_div_iff₀ hn', div_lt_iff₀ hn']
  constructor <;> intro h <;> constructor <;> linarith

private theorem rescale_unit (n : ℕ) (hn : 0 < n) (x : ℝ) :
    rescale n x ∈ Ico 0 1 ↔ x ∈ Ico (-(n:ℝ)) n := by
  rw [rescale_mem n hn, mul_zero, zero_sub, mul_one, two_mul, add_sub_cancel_right]

private theorem tag_mass (n m : ℕ) (hn : 0 < n) (i : Fin (m+1)) :
    volume.restrict (Ico (-(n:ℝ)) n) ((Grid.tag m ∘ rescale n) ⁻¹' {i}) =
      ENNReal.ofReal (2 * (n:ℝ) / ((m:ℝ) + 1)) := by
  have hme : Measurable (Grid.tag m ∘ rescale n) :=
    (Grid.tag_measurable m).comp (by unfold rescale; fun_prop)
  have he : (Grid.tag m ∘ rescale n) ⁻¹' {i} ∩ Ico (-(n:ℝ)) n =
      rescale n ⁻¹' (Grid.tag m ⁻¹' {i} ∩ Ico 0 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, Function.comp_apply, rescale_unit n hn]
  rw [Measure.restrict_apply (hme (measurableSet_singleton i)), he, Grid.tag_cell]
  have hpre (a b : ℝ) : rescale n ⁻¹' Ico a b = Ico (2*(n:ℝ)*a-n) (2*(n:ℝ)*b-n) :=
    Set.ext fun x ↦ rescale_mem n hn x a b
  rw [hpre, Real.volume_Ico]
  congr 1
  ring

/-- Each cell has area equal to the square of the spacing. -/
theorem project_mass (n m : ℕ) (hn : 0 < n) (x : Fin (m+1) × Fin (m+1)) :
    ((volume.restrict (box n)).map (project n m)).real {x} =
      (2 * (n:ℝ) / ((m:ℝ) + 1)) ^ 2 := by
  have he : project n m ⁻¹' {x} =
      ((Grid.tag m ∘ rescale n) ⁻¹' {x.1}) ×ˢ ((Grid.tag m ∘ rescale n) ⁻¹' {x.2}) := by
    ext y
    simp [project, Grid.project, rescale, Prod.ext_iff]
  rw [measureReal_def, Measure.map_apply (project_measurable n m) (measurableSet_singleton _),
    he, box, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.prod_prod,
    tag_mass n m hn, tag_mass n m hn, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sq]

private theorem tag_limit (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico (-(n:ℝ)) n) :
    Tendsto (fun k : ℕ ↦ 2 * (n:ℝ) *
      (((Grid.tag (2^k-1) (rescale n x)).val : ℝ) / (((2^k-1 : ℕ) : ℝ)+1)) - n)
      atTop (𝓝 x) := by
  have h := Grid.tag_tendsto (q := 2) le_rfl ((rescale_unit n hn x).mpr hx)
  have h' := (h.const_mul (2 * (n:ℝ))).sub_const (n:ℝ)
  rw [show 2 * (n:ℝ) * rescale n x - n = x by
    unfold rescale
    rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel_right]] at h'
  exact h'

/-- The clamped corner maps converge to the identity on the whole
half-open box. Only their almost-everywhere limit is needed. -/
theorem corner_tendsto (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂volume.restrict (box n),
      Tendsto (fun k : ℕ ↦ corner n (2^k-1) (project n (2^k-1) x)) atTop (𝓝 x) := by
  filter_upwards [ae_restrict_mem (box_measurable n)] with x hx
  exact (tag_limit n hn hx.1).prodMk_nhds (tag_limit n hn hx.2)

end Entangled.ContinuousGrid
