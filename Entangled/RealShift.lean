module

public import Entangled.Transfer
public import Entangled.ContinuousGrid

/-!
# Real tests suffice for the shifted Gaussian estimate on finite grids

Use the expansion from the finite-grid argument of `GridReal`, restricted to
the edge variables. The masks in Proposition 3 are already real. The choice
of real or imaginary part is fixed throughout the integrations in center,
shift and scale. The resulting factor is independent of every mesh and scale.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Transfer
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E]

private def phase (b : Bool) : ℂ := if b then Complex.I else 1

private def part (b : Bool) (z : ℂ) : ℂ := if b then z.im else z.re

private def partTable {X : Type} (b : E → Bool) (U : E → X → ℂ) (i : E) (x : X) :=
  part (b i) (U i x)

private theorem part_le (b : Bool) (z : ℂ) : ‖part b z‖ ≤ ‖z‖ := by
  cases b
  · simpa [part] using Complex.abs_re_le_norm z
  · simpa [part] using Complex.abs_im_le_norm z

private theorem absIntegral_split {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : X → ℂ) (g : I → X → ℂ) (c : I → ℂ)
    (hc : ∀ i, ‖c i‖ = 1) (he : ∀ x, f x = ∑ i, c i * g i x) :
    absIntegral μ f ≤ ∑ i, absIntegral μ (g i) := by
  classical
  by_cases hi : ∀ i, Integrable (g i) μ
  · have hf : Integrable f μ := by
      rw [funext he]
      exact integrable_finsetSum _ (fun i _ => (hi i).const_mul _)
    unfold absIntegral
    rw [ite_eq_left hf, funext he, integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ite_eq_left (hi i), integral_const_mul, enorm_mul, ← ofReal_norm, hc i,
      ENNReal.ofReal_one, one_mul]
  · push Not at hi
    obtain ⟨i, hi⟩ := hi
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => absIntegral μ (g j))
      (fun _ _ => bot_le) (Finset.mem_univ i))
    unfold absIntegral
    rw [ite_eq_right hi]
    exact le_top

private theorem shift_parts [DecidableEq E] (G : Graph V E) (P : Set V) (L : Forms V)
    (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (t : ℝ) (y : V → ℝ) (z : Plane) :
    localResponse G P L (values n m U) t y z ≤
      ∑ b : E → Bool, localResponse G P L (values n m (partTable b U)) t y z := by
  unfold localResponse
  refine absIntegral_split _ _ _ (fun b => ∏ i, phase (b i)) ?_ ?_
  · intro b
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by cases b i <;> simp [phase]
  intro x
  have he (i : E) : values n m U i (edge G i x) =
      ∑ b : Bool, phase b * values n m (partTable (fun _ => b) U) i (edge G i x) := by
    rw [Fintype.sum_bool]
    by_cases h : edge G i x ∈ box n
    · simpa [values, h, phase, partTable, part, add_comm, mul_comm] using
        (Complex.re_add_im (U i (project n m (edge G i x)))).symm
    · simp [values, h]
  unfold shiftedForm graphProduct
  conv_lhs => simp only [he, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

omit [Fintype E] in
private theorem values_memLp_realShift (n m : ℕ)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) : Inputs (fun _ => 1) (values n m U) volume := by
  intro i
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x => ‖U i x‖)).bddAbove
  apply (memLp_indicator_iff_restrict (box_measurable n).nullMeasurableSet).mpr
  exact MemLp.of_bound (((measurable_of_finite (U i)).comp
    (project_measurable n m)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun x => hC ⟨project n m x,rfl⟩)

private theorem lintegral_le_parts {X I : Type} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (f : X → ℝ≥0∞) (g : I → X → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (he : ∀ x, f x ≤ ∑ i, g i x) :
    (∫⁻ x, f x ∂μ) ≤ ∑ i, ∫⁻ x, g i x ∂μ := by
  rw [← lintegral_finsetSum _ (fun i _ => hg i)]
  exact lintegral_mono he

private theorem local_slice {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X × Y → ℝ≥0∞) (hf : Measurable f) (x : X) :
    Measurable (fun y : Y => f (x,y)) :=
  hf.comp ((measurable_const (a := x)).prodMk measurable_id)

private theorem shift_sum [DecidableEq E] (G : Graph V E) (P : Set V) (L : Forms V)
    (ht : Transverse G L) (β : ℝ) (n m : ℕ) (U : E → Fin (m+1) × Fin (m+1) → ℂ) :
    scales (shifted (response G P L (values n m U)) β) ≤
      ∑ b : E → Bool, scales (shifted (response G P L (values n m (partTable b U))) β) := by
  let F (b : E → Bool) := values n m (partTable b U)
  have hF (b) : Inputs (fun _ => 1) (F b) volume := values_memLp_realShift n m _
  have hm (b) := measurable_response G P L ht (F b) (hF b)
  unfold scales
  apply lintegral_le_parts
  · intro b
    exact (((shifted_measurable _ (hm b)).comp ((measurable_const (a := β)).prodMk measurable_id)).mul
      measurable_id.inv.ennreal_ofReal)
  intro t
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  unfold shifted
  apply lintegral_le_parts
  · intro b
    exact ((hm b).comp ((measurable_const (a := t)).prodMk measurable_id)).mul
      (by unfold Heat.density Heat.g; fun_prop)
  intro y
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  unfold response
  apply lintegral_le_parts
  · intro b
    exact local_slice _ (measurable_localResponse G P L ht (F b) (hF b)) (t,y)
  exact shift_parts G P L n m U t y

/-- At fixed variance, a uniform restricted estimate on real tables implies
the complex estimate with the same prescribed supports. -/
theorem complex_shift_of_real (G : Graph V E) (P : Set V) (L : Forms V)
    (ht : Transverse G L) (β : ℝ) (n m : ℕ)
    (S : E → Finset (Fin (m+1) × Fin (m+1))) (M : ℝ≥0∞)
    (hreal : ∀ U : E → Fin (m+1) × Fin (m+1) → ℂ,
      (∀ i x, ‖U i x‖ ≤ 1) → (∀ i x, x ∉ S i → U i x = 0) →
      (∀ i x, (U i x).im = 0) →
      scales (shifted (response G P L (values n m U)) β) ≤ M)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ)
    (hU : ∀ i x, ‖U i x‖ ≤ 1) (hZ : ∀ i x, x ∉ S i → U i x = 0) :
    scales (shifted (response G P L (values n m U)) β) ≤ 2 ^ Fintype.card E * M := by
  classical
  refine (shift_sum G P L ht β n m U).trans ?_
  calc
    _ ≤ ∑ _ : E → Bool, M := by
      refine Finset.sum_le_sum fun b _ => hreal (partTable b U)
        (fun i x => (part_le _ _).trans (hU i x)) ?_ ?_
      · intro i x hx
        simp [partTable, part, hZ i x hx]
      · intro i x
        cases h : b i <;> simp [partTable, part, h]
    _ = _ := by simp

end Entangled.ContinuousGrid
