module

public import Entangled.Row

@[expose] public section

/-!
# Energy over all generations for a selected leaf

At fixed column coordinate, centering the leaf multiplier gives a variance
increment. After integration in the column, uniformity of the two endpoint
digits identifies this with a Bellman increment for the actual tree law.
The boundary term is the original squared L² norm.
-/
noncomputable section
namespace Entangled
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} {q : ℕ}

private def nextCell (a h : ℝ) (k : Fin q) : Measure ℝ :=
  cell (a + (k.val : ℝ) * (h / q)) (h / q)

private theorem child_decomposition (hq : 2 ≤ q) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    cell a h = ∑ k : Fin q, ENNReal.ofReal (q : ℝ)⁻¹ • nextCell a h k := by
  ext s hs
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, nextCell]
  rw [← Finset.mul_sum, cell_split a hh hq s hs, ENNReal.ofReal_inv_of_pos hq',
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top q),
    one_mul]
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem child_integrable {B : Type} [NormedAddCommGroup B] (hq : 2 ≤ q)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (f : ℝ → B) (hf : Integrable f (cell a h)) (k : Fin q) :
    Integrable f (nextCell a h k) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [child_decomposition hq a hh, integrable_finsetSum_measure] at hf
  exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hq')).ne'
    ENNReal.ofReal_ne_top).mp (hf k (Finset.mem_univ _))

private theorem child_integral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hq : 2 ≤ q) (a : ℝ) {h : ℝ} (hh : 0 < h) (f : ℝ → B) (hf : Integrable f (cell a h)) :
    (∫ x, f x ∂cell a h) = ∑ k : Fin q, (q : ℝ)⁻¹ • ∫ x, f x ∂nextCell a h k := by
  rw [child_decomposition hq a hh, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun k _ => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  · exact fun k _ => (child_integrable hq a hh f hf k).smul_measure ENNReal.ofReal_ne_top

/-- Bessel's inequality for one bounded mean-zero digit function. -/
theorem digit_variance (hq : 2 ≤ q) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (f : ℝ → ℂ) (hf : Integrable f (cell a h))
    (c : Fin q → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (hz : ∑ k, c k = 0) :
    ‖∫ x, f x * digitFn a h c x ∂cell a h‖^2 ≤
      (∑ k : Fin q, (q : ℝ)⁻¹ * ‖∫ x, f x ∂cell (a + (k.val : ℝ) * (h / q)) (h / q)‖^2) -
      ‖∫ x, f x ∂cell a h‖^2 := by
  let z (k : Fin q) := ∫ x, f x ∂nextCell a h k
  let m := ∫ x, f x ∂cell a h
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hprob : (∑ _ : Fin q, (q : ℝ)⁻¹) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hq'.ne']
  have hm : (∑ k, (q : ℝ)⁻¹ • z k) = m := (child_integral hq a hh f hf).symm
  have hmod : Integrable (fun x => f x * digitFn a h c x) (cell a h) := by
    refine hf.mono (hf.aestronglyMeasurable.mul (measurable_digitFn _ _ _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (digitFn_norm_le_one a hh hq c hc x)
  have he (k : Fin q) : (∫ x, f x * digitFn a h c x ∂nextCell a h k) = z k * c k := by
    rw [show z k = ∫ x, f x ∂nextCell a h k from rfl, ← integral_mul_const]
    apply integral_congr_ae
    have hmem : ∀ᵐ x ∂nextCell a h k, x ∈
        Ico (a + (k.val : ℝ) * (h / q)) (a + (k.val : ℝ) * (h / q) + h / q) :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ico)
    filter_upwards [hmem] with x hx
    rw [digitFn_on_child a hh hq c k hx]
  have hcenter : (∑ k, z k * c k) = ∑ k, (z k - m) * c k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero]
  have hnorm : ‖∑ k, (z k - m) * c k‖ ≤ ∑ k, ‖z k - m‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hc k)
  have hcs : ‖∑ k, (z k - m) * c k‖^2 ≤ (∑ k, ‖z k - m‖^2) * q :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (by simpa using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin q => ‖z k - m‖) (fun _ => (1 : ℝ))))
  rw [child_integral hq a hh _ hmod]
  simp_rw [he, ← Finset.smul_sum, hcenter, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq'.le),
    mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq ?_
  change _ = (∑ k, (q : ℝ)⁻¹ * ‖z k‖^2) - ‖m‖^2
  rw [← variance_identity _ hprob z m hm, ← Finset.mul_sum]
  field_simp

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Orienting an edge at either endpoint gives the same uniform pair law. -/
theorem law_oriented (G : Graph V E) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (k : Fin q × Fin q) :
    (∑ d, if (d i, d j) = k then w t d else 0) = 1 / (q : ℝ)^2 := by
  obtain ⟨e, he⟩ := hij
  rcases pair_eq_pair_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hw.pair t e k
  · rw [← hw.pair t e k.swap]
    exact Finset.sum_congr rfl fun d _ => by simp [Prod.ext_iff, and_comm]

theorem row_pair_average (G : Graph V E) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (b : Fin q → Fin q → ℝ) :
    (∑ d, w t d * b (d i) (d j)) =
      ∑ l, (q : ℝ)⁻¹ * ∑ k, (q : ℝ)⁻¹ * b k l := by
  calc
    _ = ∑ z : Fin q × Fin q, (∑ d, if (d i, d j) = z then w t d else 0) * b z.1 z.2 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      simp only [law_oriented G w hw i j hij, one_div, pow_two, mul_inv,
        mul_assoc, Finset.mul_sum]

private def pairCell (i j : V) (t : Path V q) : Measure Plane :=
  (cell (base t i) (width t)).prod (cell (base t j) (width t))

private theorem pair_decomposition (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) :
    pairCell i j t = ∑ d, ENNReal.ofReal (w t d) • pairCell i j (d :: t) := by
  have hμ (v : Path V q) (a : V) := cell_probability (base v a) (width_pos v hq)
  have := hμ t i
  have := hμ t j
  refine Measure.prod_eq ?_
  intro s r hs hr
  rw [Measure.finsetSum_apply]
  have he (d : Digit V q) : pairCell i j (d :: t) (s ×ˢ r) =
      cell (base (d :: t) i) (width (d :: t)) s * cell (base (d :: t) j) (width (d :: t)) r := by
    have := hμ (d :: t) j
    exact Measure.prod_prod _ _
  simp only [Measure.smul_apply, smul_eq_mul, he, base, width]
  exact cell_pair_split (D := Digit V q) hq (fun d => d i) (fun d => d j)
    (w t) (hw.nonneg t) (law_oriented G w hw i j hij t) (base t i) (base t j)
    (width_pos t hq) hs hr

theorem row_boundary (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (i j : V) (hij : Joined G i j)
    (F : Plane → ℂ) (hF : MemLp F 2 square) (N : ℕ) :
    level w N [] (rowPotential i j F) ≤ (eLpNorm F 2 square).toReal^2 := by
  let H (t : Path V q) := ∫ z, ‖F z‖^2 ∂pairCell i j t
  have hstep (t : Path V q) : (∑ d, w t d * H (d :: t)) = H t := by
    unfold H
    rw [pair_decomposition G hq w hw i j hij t, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg t d), smul_eq_mul]
    · intro d _
      have h := rectangle_memLp hq i j F hF (d :: t) (d :: t)
      exact ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).smul_measure
        ENNReal.ofReal_ne_top
  have he : level w N [] H = H [] := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [level_last]
      simp_rw [hstep]
      exact ih
  refine (level_mono hw.nonneg N [] fun t _ => rowPotential_le hq i j F hF t).trans_eq ?_
  exact he.trans (sq_integral_eq hF).symm


/-- The expected child increase of the unmodulated potential controls the
modulated row energy. The column digit need not be independent of other
columns in the graph. -/
theorem row_increment (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (i j : V) (hij : Joined G i j)
    (F : Plane → ℂ) (hF : MemLp F 2 square)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ) (hj : j ∈ P)
    (t : Path V q) :
    rowEnergy i j F σ t ≤ (∑ d, w t d * rowPotential i j F (d :: t)) - rowPotential i j F t := by
  let μ := cell (base t i) (width t)
  let ν := cell (base t j) (width t)
  let μ' (k : Fin q) := nextCell (base t i) (width t) k
  let m (l : Fin q) (x : ℝ) := ∫ y, F (x,y) ∂nextCell (base t j) (width t) l
  let b (k l : Fin q) := ∫ x, ‖m l x‖^2 ∂μ' k
  let g (x : ℝ) := ∑ l : Fin q, (q : ℝ)⁻¹ * ‖m l x‖^2
  have hm (l : Fin q) : Integrable (fun x => ‖m l x‖^2) μ :=
    rowMean_sq_integrable hq i j F hF t ((fun _ => l) :: t)
  have hg (l : Fin q) : Integrable (fun x => (q : ℝ)⁻¹ * ‖m l x‖^2) μ :=
    (hm l).const_mul _
  have hid : (∑ d, w t d * rowPotential i j F (d :: t)) = ∫ x, g x ∂μ := by
    change (∑ d, w t d * b (d i) (d j)) = _
    rw [row_pair_average G w hw i j hij t b]
    unfold g
    rw [integral_finsetSum _ (fun l _ => hg l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, child_integral hq _ (width_pos t hq) _ (hm l)]
    rfl
  have hμ : IsProbabilityMeasure μ := cell_probability _ (width_pos t hq)
  have hν : IsProbabilityMeasure ν := cell_probability _ (width_pos t hq)
  have hrect : MemLp F 2 (μ.prod ν) := rectangle_memLp hq i j F hF t t
  have hr := row_memLp hq i j F hF σ P hs t
  rw [hid, rowPotential, ← integral_sub (integrable_finsetSum _ (fun l _ => hg l))
    (rowMean_sq_integrable hq i j F hF t t)]
  refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr)
    ((integrable_finsetSum _ (fun l _ => hg l)).sub
      (rowMean_sq_integrable hq i j F hF t t)) ?_
  filter_upwards [(hrect.integrable (by norm_num)).prod_right_ae] with x hx
  exact digit_variance hq (base t j) (width_pos t hq) (fun y => F (x,y)) hx (σ t j)
    (hs.bound t j) (hs.cancel t j hj)

/-- The selected leaf estimate with constant one, uniformly in the depth. -/
theorem row_energy_sum (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (i j : V) (hij : Joined G i j)
    (F : Plane → ℂ) (hF : MemLp F 2 square)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ) (hj : j ∈ P) (N : ℕ) :
    (∑ n ∈ Finset.range N, level w n [] (rowEnergy i j F σ)) ≤ (eLpNorm F 2 square).toReal^2 := by
  refine (tree_telescope hw.nonneg N _ (rowPotential i j F)
    (fun t _ => row_increment G hq w hw i j hij F hF σ P hs hj t)).trans ?_
  exact (sub_le_self _ (integral_nonneg (fun _ => sq_nonneg _))).trans
    (row_boundary G hq w hw i j hij F hF N)

end Entangled
