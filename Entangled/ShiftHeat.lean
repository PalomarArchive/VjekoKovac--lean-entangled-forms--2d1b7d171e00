module

public import Entangled.ShiftCells
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian heat equation on the finite cells

The cell integrals depend smoothly enough on centre and scale to use the
one-dimensional heat identity before assembling matrices. A local majorant
by a polynomial times an integrable Gaussian covers unbounded cells as well
as bounded ones. These results concern the reference Gaussian masses only.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real Filter
open scoped Topology

section Domination

private theorem poly_bound (a b c x : ℝ) :
    |a*x^2 + b*x + c| ≤ (|a|+|b|+|c|)*(x^2+1) := by
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), add_mul, add_mul]
  have hx : |x| ≤ x^2+1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],
    by nlinarith [sq_nonneg (x-1)]⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
    (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [sq_nonneg x]))

private theorem gaussian_majorant {s S : ℝ} (hs : 0 < s) (hS : s ≤ S)
    (a b c p x : ℝ) :
    ‖(a*x^2 + b*x + c) * Heat.g s (x-p)‖ ≤
      ((|a|+|b|+|c|) * exp (p^2/(2*s)) / √(2*π*s)) *
      ((x^2+1) * exp (-(1/(4*S)) * x^2)) := by
  have hp := hs.trans_le hS
  have he : -(x-p)^2 / (2*s) ≤ p^2/(2*s) + -(1/(4*S)) * x^2 := by
    calc
      _ ≤ p^2/(2*s) - x^2/(4*s) := by
        field_simp
        nlinarith [sq_nonneg (x - 2*p)]
      _ ≤ _ := by
        rw [neg_mul, one_div, mul_comm _ (x^2), ← div_eq_mul_inv, ← sub_eq_add_neg]
        exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith)) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Heat.g_pos hs _), Heat.g]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at h
  refine (mul_le_mul (poly_bound a b c x) (div_le_div_of_nonneg_right h (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  ring

private theorem gaussian_dom {X : Type} [TopologicalSpace X] {u : X} {s p a b c : X → ℝ}
    (hs : ContinuousAt s u) (hp : ContinuousAt p u)
    (ha : ContinuousAt a u) (hb : ContinuousAt b u) (hc : ContinuousAt c u)
    (hpos : 0 < s u) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ᶠ v in 𝓝 u,
      ∀ x : ℝ, ‖(a v*x^2 + b v*x + c v) * Heat.g (s v) (x-p v)‖ ≤ B x := by
  let C (v : X) := (|a v|+|b v|+|c v|)*exp (p v^2/(2*s v)) / √(2*π*s v)
  have hC : ContinuousAt C u := by
    unfold C
    fun_prop (disch := positivity)
  let d := 1/(4*(s u + 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun x => (C u+1) * ((x^2+1)*exp (-d*x^2)), ?_, ?_⟩
  · have hi : Integrable (fun x : ℝ => x^2 * exp (-d*x^2)) := by
      simpa only [Real.rpow_two] using
        integrable_rpow_mul_exp_neg_mul_sq hd (by norm_num : (-1:ℝ) < 2)
    simp_rw [add_mul ((_ : ℝ)^2) 1, one_mul]
    exact (hi.add (integrable_exp_neg_mul_sq hd)).const_mul _
  filter_upwards [hs.eventually (lt_mem_nhds hpos),
    hs.eventually (gt_mem_nhds (lt_add_one (s u))),
    hC.eventually (gt_mem_nhds (lt_add_one (C u)))] with v h h' hv x
  exact (gaussian_majorant h h'.le (a v) (b v) (c v) (p v) x).trans
    (mul_le_mul_of_nonneg_right hv.le (by positivity))


private theorem differentiate {μ : Measure ℝ} (hμ : μ ≤ volume)
    {F D : ℝ → ℝ → ℝ} {u : ℝ} {s p a b c : ℝ → ℝ}
    (hs : ContinuousAt s u) (hp : ContinuousAt p u)
    (ha : ContinuousAt a u) (hb : ContinuousAt b u) (hc : ContinuousAt c u)
    (hpos : 0 < s u)
    (hF : ∀ v, Measurable (F v)) (hI : Integrable (F u) μ)
    (hD : ∀ v x, D v x = (a v*x^2 + b v*x + c v) * Heat.g (s v) (x-p v))
    (hder : ∀ᶠ v in 𝓝 u, ∀ x, HasDerivAt (fun w => F w x) (D v x) v) :
    Integrable (D u) μ ∧ HasDerivAt (fun v => ∫ x, F v x ∂μ) (∫ x, D u x ∂μ) u := by
  obtain ⟨B,hB,h⟩ := gaussian_dom hs hp ha hb hc hpos
  have he : Measurable (D u) := by
    rw [show D u = _ from funext (hD u)]
    unfold Heat.g
    fun_prop
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (h.and hder)
    (.of_forall fun v => (hF v).aestronglyMeasurable) hI he.aestronglyMeasurable
    (ae_of_all _ fun x v hv => by rw [hD]; exact hv.1 x)
    (hB.mono_measure hμ) (ae_of_all _ fun x _ hv => hv.2 x)

private theorem parametric_continuity {μ : Measure ℝ} (hμ : μ ≤ volume)
    {X : Type} [TopologicalSpace X] [FirstCountableTopology X] {u : X} {s p a b c : X → ℝ}
    (hs : ContinuousAt s u) (hp : ContinuousAt p u)
    (ha : ContinuousAt a u) (hb : ContinuousAt b u) (hc : ContinuousAt c u)
    (hpos : 0 < s u) :
    ContinuousAt (fun v => ∫ x, (a v*x^2 + b v*x + c v) * Heat.g (s v) (x-p v) ∂μ) u := by
  obtain ⟨B,hB,h⟩ := gaussian_dom hs hp ha hb hc hpos
  refine continuousAt_of_dominated ?_ ?_ (hB.mono_measure hμ) ?_
  · refine .of_forall fun v => Measurable.aestronglyMeasurable ?_
    unfold Heat.g
    fun_prop
  · exact h.mono fun v hv => ae_of_all _ hv
  · refine ae_of_all _ fun x => ?_
    unfold Heat.g
    fun_prop (disch := positivity)

end Domination

/-- Gaussian reference mass, with a general variance and an arbitrary
measurable cell represented by the restriction μ of Lebesgue measure. -/
def gaussianCell (μ : Measure ℝ) (s p : ℝ) : ℝ :=
  ∫ x, Heat.g s (x-p) ∂μ

/-- Variation of a Gaussian cell in its centre. -/
def gaussianCellFirst (μ : Measure ℝ) (s p : ℝ) : ℝ :=
  ∫ x, (x-p)/s * Heat.g s (x-p) ∂μ

/-- Second variation in the centre. -/
def gaussianCellSecond (μ : Measure ℝ) (s p : ℝ) : ℝ :=
  ∫ x, ((x-p)^2 - s)/s^2 * Heat.g s (x-p) ∂μ

variable {μ : Measure ℝ}

theorem gaussianCell_first (hμ : μ ≤ volume) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    Integrable (fun x => (x-p)/s * Heat.g s (x-p)) μ ∧
    HasDerivAt (gaussianCell μ s) (gaussianCellFirst μ s p) p := by
  refine differentiate hμ (u := p) (F := fun u x => Heat.g s (x-u))
    (D := fun u x => (x-u)/s * Heat.g s (x-u))
    (s := fun _ => s) (p := id) (a := fun _ => 0) (b := fun _ => 1/s) (c := fun u => -u/s)
    continuousAt_const continuousAt_id continuousAt_const continuousAt_const
    (by fun_prop (disch := positivity)) hs
    (fun u => by unfold Heat.g; fun_prop)
    (((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ) (fun u x => ?_)
    (.of_forall fun u x => Heat.g_center hs x u)
  dsimp only [id_eq]
  ring

theorem gaussianCell_second (hμ : μ ≤ volume) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    Integrable (fun x => ((x-p)^2 - s)/s^2 * Heat.g s (x-p)) μ ∧
    HasDerivAt (gaussianCellFirst μ s) (gaussianCellSecond μ s p) p := by
  refine differentiate hμ (u := p) (F := fun u x => (x-u)/s * Heat.g s (x-u))
    (D := fun u x => ((x-u)^2-s)/s^2 * Heat.g s (x-u))
    (s := fun _ => s) (p := id) (a := fun _ => 1/s^2) (b := fun u => -2*u/s^2)
    (c := fun u => (u^2-s)/s^2) continuousAt_const continuousAt_id continuousAt_const
    (by fun_prop (disch := positivity)) (by fun_prop (disch := positivity)) hs
    (fun u => by unfold Heat.g; fun_prop)
    (gaussianCell_first hμ hs p).1 (fun u x => ?_) (.of_forall fun u x => ?_)
  · dsimp only [id_eq]
    ring
  · convert (((hasDerivAt_id' u).const_sub x).div_const s).fun_mul (Heat.g_center hs x u) using 1
    field_simp
    ring

theorem gaussianCell_variance (hμ : μ ≤ volume) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    HasDerivAt (fun u => gaussianCell μ u p) (gaussianCellSecond μ s p / 2) s := by
  have h := differentiate hμ (u := s) (F := fun u x => Heat.g u (x-p))
    (D := fun u x => ((x-p)^2-u)/(2*u^2) * Heat.g u (x-p))
    (s := id) (p := fun _ => p) (a := fun u => 1/(2*u^2)) (b := fun u => -p/u^2)
    (c := fun u => (p^2-u)/(2*u^2)) continuousAt_id continuousAt_const
    (by fun_prop (disch := positivity)) (by fun_prop (disch := positivity))
    (by fun_prop (disch := positivity)) hs (fun u => by unfold Heat.g; fun_prop)
    (((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ)
    (by intro u x; dsimp only [id_eq]; ring)
    ((lt_mem_nhds hs).mono fun u hu x => Heat.g_variance hu (x-p))
  convert h.2 using 1
  · rfl
  unfold gaussianCellSecond
  rw [← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem gaussianCell_scale (hμ : μ ≤ volume) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (p : ℝ) :
    HasDerivAt (fun u => gaussianCell μ (α*u^2) p)
      (α*t * gaussianCellSecond μ (α*t^2) p) t := by
  convert (gaussianCell_variance hμ (by positivity : 0 < α*t^2) p).comp t
    (((hasDerivAt_id' t).fun_pow 2).const_mul α) using 1
  · rfl
  norm_num
  ring

/-- The factor on the right is αt², with no boundary correction for the cell. -/
theorem gaussianCell_heat (hμ : μ ≤ volume) {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (p : ℝ) :
    t * deriv (fun u => gaussianCell μ (α*u^2) p) t =
      α*t^2 * deriv (deriv (gaussianCell μ (α*t^2))) p := by
  have hs : 0 < α*t^2 := by positivity
  have h : deriv (gaussianCell μ (α*t^2)) = gaussianCellFirst μ (α*t^2) :=
    funext fun u => (gaussianCell_first hμ hs u).2.deriv
  rw [h, (gaussianCell_second hμ hs p).2.deriv, (gaussianCell_scale hμ hα ht p).deriv]
  ring

theorem gaussianCell_positive (hμ : μ ≤ volume) (h : μ ≠ 0) {s : ℝ} (hs : 0 < s) (p : ℝ) :
    0 < gaussianCell μ s p := by
  have hsp : Function.support (fun x => Heat.g s (x-p)) = univ :=
    eq_univ_of_forall (fun x => (Heat.g_pos hs (x-p)).ne')
  rw [gaussianCell, integral_pos_iff_support_of_nonneg (fun _ => (Heat.g_pos hs _).le)
    (((Heat.g_integrable hs).comp_sub_right p).mono_measure hμ), hsp]
  exact Measure.measure_univ_pos.mpr h

section Continuity

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {u : X} {s p : X → ℝ}

theorem gaussianCell_continuousAt (hμ : μ ≤ volume)
    (hs : ContinuousAt s u) (hp : ContinuousAt p u) (hpos : 0 < s u) :
    ContinuousAt (fun v => gaussianCell μ (s v) (p v)) u := by
  simpa only [zero_mul, zero_add, one_mul, gaussianCell] using
    parametric_continuity hμ hs hp (a := fun _ => 0) (b := fun _ => 0) (c := fun _ => 1)
      continuousAt_const continuousAt_const continuousAt_const hpos

theorem gaussianCellFirst_continuousAt (hμ : μ ≤ volume)
    (hs : ContinuousAt s u) (hp : ContinuousAt p u) (hpos : 0 < s u) :
    ContinuousAt (fun v => gaussianCellFirst μ (s v) (p v)) u := by
  have he (v : X) (x : ℝ) : (x-p v)/s v = 0*x^2 + 1/s v*x + -p v/s v := by ring
  simp_rw [gaussianCellFirst, he]
  exact parametric_continuity hμ hs hp continuousAt_const
    (by fun_prop (disch := positivity)) (by fun_prop (disch := positivity)) hpos

theorem gaussianCellSecond_continuousAt (hμ : μ ≤ volume)
    (hs : ContinuousAt s u) (hp : ContinuousAt p u) (hpos : 0 < s u) :
    ContinuousAt (fun v => gaussianCellSecond μ (s v) (p v)) u := by
  have he (v : X) (x : ℝ) :
      ((x-p v)^2 - s v) / s v ^ 2 = 1/s v^2*x^2 + (-2*p v/s v^2)*x +
        ((p v)^2 - s v)/s v^2 := by ring
  simp_rw [gaussianCellSecond, he]
  exact parametric_continuity hμ hs hp
    (by fun_prop (disch := positivity)) (by fun_prop (disch := positivity))
    (by fun_prop (disch := positivity)) hpos

end Continuity

section Grid

variable {V : Type}

/-- The reference measure of a cell prior to Gaussian weighting. -/
def cellMeasure (n m : ℕ) (a : Fin (m+2)) : Measure ℝ :=
  volume.restrict (symbol n m ⁻¹' {a})

theorem shiftMass_cell (n m : ℕ) (t p : ℝ) (a : Fin (m+2)) :
    shiftMass n m t p a = gaussianCell (cellMeasure n m a) (2*t^2) p := by
  rw [shiftMass, fibre, integral_indicator (symbol_measurable n m (measurableSet_singleton a))]
  rfl

theorem shiftWeight_cell (n m : ℕ) {P : Set V} {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (hi : i ∈ P) (a : Fin (m+2)) :
    shiftWeight n m P t p i a = -t * gaussianCellFirst (cellMeasure n m a) (t^2) p := by
  rw [shiftWeight, fibre, integral_indicator (symbol_measurable n m (measurableSet_singleton a)),
    gaussianCellFirst, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [shiftFactor, ite_eq_left hi, Heat.odd_center ht x p,
    (Heat.g_center (sq_pos_of_pos ht) x p).deriv]

theorem shiftMass_heat (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) (a : Fin (m+2)) :
    t * deriv (fun u => shiftMass n m u p a) t =
      2*t^2 * deriv (deriv (fun u => shiftMass n m t u a)) p := by
  simp_rw [shiftMass_cell]
  exact gaussianCell_heat Measure.restrict_le_self (by norm_num) ht p

/-- Signed mass at the selected vertex uses centre differentiation at variance
t², whereas the mask is averaged against mass at variance 2t². -/
theorem shiftMask_center (n m : ℕ) {P : Set V} {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (hi : i ∈ P) (a : Fin (m+2)) :
    shiftMass n m t p a * shiftMask n m P t p i a =
      -t * deriv (gaussianCell (cellMeasure n m a) (t^2)) p := by
  rw [shiftMass_mul_mask n m P ht, shiftWeight_cell n m ht p i hi,
    (gaussianCell_first (μ := cellMeasure n m a) Measure.restrict_le_self
      (sq_pos_of_pos ht) p).2.deriv]

theorem shiftMass_comparison (n m : ℕ) {t : ℝ} (ht : 0 < t)
    (p : ℝ) (a : Fin (m+2)) :
    gaussianCell (cellMeasure n m a) (t^2) p ≤ √2 * shiftMass n m t p a := by
  rw [shiftMass_cell, gaussianCell, gaussianCell, ← integral_const_mul]
  have hμ : cellMeasure n m a ≤ volume := Measure.restrict_le_self
  exact integral_mono (((Heat.g_integrable (sq_pos_of_pos ht)).comp_sub_right p).mono_measure hμ)
    ((((Heat.g_integrable (by positivity)).comp_sub_right p).mono_measure hμ).const_mul _)
    (fun x => Heat.gaussian_comparison ht (x-p))

variable {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {u : X} {t p : X → ℝ}

theorem shiftMass_continuousAt (n m : ℕ) (a : Fin (m+2)) (ht : ContinuousAt t u)
    (hp : ContinuousAt p u) (hpos : 0 < t u) :
    ContinuousAt (fun v => shiftMass n m (t v) (p v) a) u := by
  simp_rw [shiftMass_cell]
  exact gaussianCell_continuousAt Measure.restrict_le_self (by fun_prop) hp (by positivity)

theorem shiftWeight_continuousAt (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2))
    (ht : ContinuousAt t u) (hp : ContinuousAt p u) (hpos : 0 < t u) :
    ContinuousAt (fun v => shiftWeight n m P (t v) (p v) i a) u := by
  by_cases hi : i ∈ P
  · have hc := gaussianCellFirst_continuousAt (μ := cellMeasure n m a)
      Measure.restrict_le_self (ht.pow 2) hp (sq_pos_of_pos hpos)
    refine (ht.neg.mul hc).congr ?_
    filter_upwards [ht.eventually (lt_mem_nhds hpos)] with v hv
    exact (shiftWeight_cell n m hv (p v) i hi a).symm
  · have he (r : ℝ) : shiftFactor P r i = Heat.g (2*r^2) := funext fun _ => ite_eq_right hi
    simp_rw [shiftWeight, he]
    exact shiftMass_continuousAt n m a ht hp hpos

theorem shiftMask_continuousAt (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2))
    (ht : ContinuousAt t u) (hp : ContinuousAt p u) (hpos : 0 < t u) :
    ContinuousAt (fun v => shiftMask n m P (t v) (p v) i a) u := by
  by_cases hi : i ∈ P
  · simp only [shiftMask, ite_eq_left hi]
    by_cases h : cellMeasure n m a = 0
    · simp only [shiftMass_cell, h, gaussianCell, integral_zero_measure, div_zero]
      exact continuousAt_const
    · have hmass : 0 < shiftMass n m (t u) (p u) a := by
        rw [shiftMass_cell]
        exact gaussianCell_positive Measure.restrict_le_self h (by positivity) _
      exact (shiftWeight_continuousAt n m P i a ht hp hpos).div
        (shiftMass_continuousAt n m a ht hp hpos) hmass.ne'
  · simp only [shiftMask, ite_eq_right hi]
    exact continuousAt_const

theorem unitShiftMask_continuousAt (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2))
    (ht : ContinuousAt t u) (hp : ContinuousAt p u) (hpos : 0 < t u) :
    ContinuousAt (fun v => unitShiftMask n m P (t v) (p v) i a) u :=
  (shiftMask_continuousAt n m P i a ht hp hpos).div_const _

end Grid


end Entangled.ContinuousGrid
