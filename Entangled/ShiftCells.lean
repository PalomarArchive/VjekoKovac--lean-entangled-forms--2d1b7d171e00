module

public import Entangled.ContinuousCells
public import Entangled.Transfer
public import Entangled.Atom

/-!
# Shifted Gaussians on the continuous grid

The shifts, centres and scales in Proposition 3 remain continuous. For a finite
input array, each vertex can be integrated separately on each grid cell. This
gives exactly the finite graph form with probability masses and, on selected
vertices, centred real multipliers bounded by √2. The outside label carries
zero input values but participates in both identities for the masses.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

open MeasureTheory Set Classical
open scoped ENNReal

variable {V E : Type}

/-- One factor of the Proposition 3 kernel, before translation. -/
def shiftFactor (P : Set V) (t : ℝ) (i : V) (x : ℝ) : ℝ :=
  if i ∈ P then Heat.h (t^2) x else Heat.g (((2:ℕ):ℝ)*t^2) x

theorem shiftFactor_bound (P : Set V) {t : ℝ} (ht : 0 < t) (i : V) (x : ℝ) :
    |shiftFactor P t i x| ≤ Real.sqrt 2 * Heat.g (2*t^2) x := by
  have hp := Heat.g_pos (by positivity : 0 < 2*t^2) x
  by_cases hi : i ∈ P
  · rw [shiftFactor, ite_eq_left hi]
    have h := Heat.odd_multiplier_bound ht x
    rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  · rw [shiftFactor, ite_eq_right hi, Nat.cast_ofNat, abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le (by norm_num)

theorem shiftFactor_integrable (P : Set V) {t : ℝ} (ht : 0 < t) (i : V) :
    Integrable (shiftFactor P t i) := by
  have h := Heat.g_integrable (by positivity : 0 < 2*t^2)
  refine (h.const_mul (Real.sqrt 2)).mono' ?_ (ae_of_all _ fun x => ?_)
  · by_cases hi : i ∈ P
    · have hp := sq_pos_of_pos ht
      apply Measurable.aestronglyMeasurable
      unfold shiftFactor Heat.h
      simp only [ite_eq_left hi, (Heat.g_spatial hp _).deriv]
      unfold Heat.g
      fun_prop
    · have he : shiftFactor P t i = Heat.g (2*t^2) := funext fun _ => ite_eq_right hi
      rw [he]
      exact h.aestronglyMeasurable
  · exact (Real.norm_eq_abs _).trans_le (shiftFactor_bound P ht i x)

theorem kernel_integrable [Fintype V] (P : Set V) {t : ℝ} (ht : 0 < t) :
    Integrable (Transfer.kernel P t) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := shiftFactor P t)
    (shiftFactor_integrable P ht)

theorem shiftFactor_cancel {P : Set V} {t : ℝ} (ht : 0 < t) (i : V) (hi : i ∈ P) :
    (∫ x, shiftFactor P t i x) = 0 := by
  have hodd (x : ℝ) : shiftFactor P t i (-x) = -shiftFactor P t i x := by
    simp only [shiftFactor, ite_eq_left hi, Heat.h, (Heat.g_spatial (sq_pos_of_pos ht) _).deriv,
      Heat.g, neg_sq]
    ring
  have h := integral_neg_eq_self (shiftFactor P t i) volume
  simp_rw [hodd, integral_neg] at h
  linarith

/-- All fibres, including the exterior one, for a translated univariate kernel. -/
def fibre (n m : ℕ) (f : ℝ → ℝ) (p : ℝ) (a : Fin (m+2)) : ℝ → ℝ :=
  (symbol n m ⁻¹' {a}).indicator (fun x => f (x-p))

theorem fibre_integrable (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f)
    (p : ℝ) (a : Fin (m+2)) : Integrable (fibre n m f p a) :=
  (hf.comp_sub_right p).indicator (symbol_measurable n m (measurableSet_singleton a))

theorem sum_fibre (n m : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    (∑ a, ∫ x, fibre n m f p a x) = ∫ x, f x := by
  rw [← integral_finsetSum _ (fun a _ => fibre_integrable n m hf p a),
    ← integral_sub_right_eq_self f p]
  apply integral_congr_ae
  filter_upwards with x
  simp [fibre, Set.indicator]

/-- Probability of the cell with respect to the variance-2t² Gaussian. -/
def shiftMass (n m : ℕ) (t p : ℝ) (a : Fin (m+2)) : ℝ :=
  ∫ x, fibre n m (Heat.g (((2:ℕ):ℝ)*t^2)) p a x

/-- Signed masses used before passing to the cell averages. -/
def shiftWeight (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  ∫ x, fibre n m (shiftFactor P t i) p a x

theorem shiftMass_nonneg (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) (a : Fin (m+2)) :
    0 ≤ shiftMass n m t p a :=
  integral_nonneg fun x => by
    unfold fibre
    exact Set.indicator_nonneg (fun _ _ => (Heat.g_pos (by positivity) _).le) x

theorem shiftMass_sum (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    ∑ a, shiftMass n m t p a = 1 :=
  (sum_fibre n m (Heat.g_integrable (by positivity : 0 < 2*t^2)) p).trans
    (Heat.g_mass (by positivity))

theorem shiftWeight_bound (n m : ℕ) (P : Set V) {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (a : Fin (m+2)) :
    |shiftWeight n m P t p i a| ≤ Real.sqrt 2 * shiftMass n m t p a := by
  unfold shiftWeight shiftMass
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((fibre_integrable n m (Heat.g_integrable (by positivity)) p a).const_mul _)
    (ae_of_all _ fun x => ?_)
  by_cases hx : symbol n m x = a
  · simpa [fibre, hx, Real.norm_eq_abs] using shiftFactor_bound P ht i (x-p)
  · simp [fibre, hx]

/-- Cell average of the odd multiplier. It is zero at a massless selected cell.
Unselected vertices have the constant multiplier one. -/
def shiftMask (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  if i ∈ P then shiftWeight n m P t p i a / shiftMass n m t p a else 1

theorem shiftMask_outside (n m : ℕ) {P : Set V} (t p : ℝ) (i : V) (hi : i ∉ P)
    (a : Fin (m+2)) : shiftMask n m P t p i a = 1 := by
  rw [shiftMask, ite_eq_right hi]

theorem shiftMask_bound (n m : ℕ) (P : Set V) {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (a : Fin (m+2)) :
    |shiftMask n m P t p i a| ≤ Real.sqrt 2 := by
  by_cases hi : i ∈ P
  · rw [shiftMask, ite_eq_left hi, abs_div, abs_of_nonneg (shiftMass_nonneg n m ht p a)]
    rcases (shiftMass_nonneg n m ht p a).eq_or_lt with h|h
    · rw [← h, div_zero]; positivity
    · exact (div_le_iff₀ h).mpr (shiftWeight_bound n m P ht p i a)
  · rw [shiftMask_outside n m t p i hi]; norm_num

theorem shiftMass_mul_mask (n m : ℕ) (P : Set V) {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (a : Fin (m+2)) :
    shiftMass n m t p a * shiftMask n m P t p i a = shiftWeight n m P t p i a := by
  by_cases hi : i ∈ P
  · rw [shiftMask, ite_eq_left hi]
    by_cases h : shiftMass n m t p a = 0
    · have hb := shiftWeight_bound n m P ht p i a
      rw [h, mul_zero] at hb
      rw [h, zero_mul, abs_nonpos_iff.mp hb]
    · exact mul_div_cancel₀ _ h
  · rw [shiftMask_outside n m t p i hi, mul_one]
    have he : shiftFactor P t i = Heat.g (2*t^2) := by
      funext x
      exact ite_eq_right hi
    rw [shiftWeight, he, shiftMass, Nat.cast_ofNat]

theorem shiftMask_cancel (n m : ℕ) {P : Set V} {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (hi : i ∈ P) :
    ∑ a, shiftMass n m t p a * shiftMask n m P t p i a = 0 := by
  simp_rw [shiftMass_mul_mask n m P ht, shiftWeight]
  exact (sum_fibre n m (shiftFactor_integrable P ht i) p).trans (shiftFactor_cancel ht i hi)

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The finite weighted graph at one scale, shift and centre. -/
def shiftTable (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : ℝ) (y : V → ℝ) (z : Plane) : ℂ :=
  Atom.total G (fun i => shiftMass n m t (L i z + y i))
    (fun i a => (shiftMask n m P t (L i z + y i) i a : ℂ))
    (fun e a => pad m (U e) a.1 a.2)

omit [DecidableEq V] in
private theorem fibre_prod (n m : ℕ) (f : V → ℝ → ℝ) (p : V → ℝ)
    (x : V → ℝ) (a : V → Fin (m+2)) :
    (∏ i, fibre n m (f i) (p i) (a i) (x i)) =
      if (fun j => symbol n m (x j)) = a then ∏ i, f i (x i - p i) else 0 := by
  split
  · rename_i h
    subst a
    exact Finset.prod_congr rfl fun i _ => by simp [fibre]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [fibre, hi]

/-- Fubini with the indicators of all the cells. This gives integrability on
the whole space in addition to the signed identity. -/
private theorem integrate_cells (n m : ℕ) (f : V → ℝ → ℝ) (hf : ∀ i, Integrable (f i))
    (p : V → ℝ) (w : (V → Fin (m+2)) → ℂ) :
    let F (x : V → ℝ) := w (fun i => symbol n m (x i)) * ((∏ i, f i (x i - p i) : ℝ) : ℂ)
    Integrable F ∧ (∫ x, F x) =
      ∑ a, w a * ((∏ i, ∫ s, fibre n m (f i) (p i) (a i) s : ℝ) : ℂ) := by
  intro F
  let g (a : V → Fin (m+2)) (i : V) := fibre n m (f i) (p i) (a i)
  let H (a : V → Fin (m+2)) (x : V → ℝ) := w a * ((∏ i, g a i (x i) : ℝ) : ℂ)
  have ih (a) : Integrable (H a) := by
    have hg : Integrable (fun x : V → ℝ => ∏ i, g a i (x i)) :=
      Integrable.fintype_prod (μ := fun _ => volume) (f := g a)
        (fun i => fibre_integrable n m (hf i) (p i) (a i))
    exact hg.ofReal.const_mul (w a)
  have he : F = fun x => ∑ a, H a x := by
    funext x
    simp [F, H, g, fibre_prod, apply_ite Complex.ofReal, mul_ite]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun a _ => ih a), ?_⟩
  rw [integral_finsetSum _ (fun a _ => ih a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold H
  rw [integral_const_mul, integral_complex_ofReal, integral_fintype_prod_volume_eq_prod (g a)]

theorem shiftTable_integral (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) {t : ℝ} (ht : 0 < t)
    (y : V → ℝ) (z : Plane) :
    Integrable (Transfer.shiftedForm G P L (values n m U) t y z) ∧
    (∫ x, Transfer.shiftedForm G P L (values n m U) t y z x) =
      shiftTable n m G P L U t y z := by
  let p (i : V) := L i z + y i
  let w (a : V → Fin (m+2)) := ∏ e, pad m (U e) (a (G.left e)) (a (G.right e))
  have he (x : V → ℝ) :
      graphProduct G (values n m U) x = w (fun i => symbol n m (x i)) :=
    Finset.prod_congr rfl fun e _ => (pad_symbol n m (U e) (x (G.left e)) (x (G.right e))).symm
  have hk (x : V → ℝ) : Transfer.kernel P t (x - center L z - y) =
      ∏ i, shiftFactor P t i (x i - p i) := by
    simp only [Transfer.kernel, Pi.sub_apply, center, shiftFactor, Nat.cast_ofNat, p, sub_add_eq_sub_sub]
  unfold Transfer.shiftedForm
  simp_rw [he, hk]
  have h := integrate_cells n m (shiftFactor P t) (shiftFactor_integrable P ht) p w
  refine ⟨h.1, h.2.trans ?_⟩
  unfold shiftTable Atom.total
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, Complex.ofReal_prod]
  refine congrArg (· * w a) (Finset.prod_congr rfl fun i _ => ?_)
  rw [← Complex.ofReal_mul, shiftMass_mul_mask n m P ht]
  rfl

/-- Exact reduction of the local response. The modulus stays outside the
complex contraction, with no restriction on the finite input values. -/
theorem shiftTable_eq (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) {t : ℝ} (ht : 0 < t)
    (y : V → ℝ) (z : Plane) :
    Transfer.localResponse G P L (values n m U) t y z = ‖shiftTable n m G P L U t y z‖ₑ := by
  obtain ⟨hi, he⟩ := shiftTable_integral n m G P L U ht y z
  rw [Transfer.localResponse, absIntegral, ite_eq_left hi, he]

theorem shiftTable_scales (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (β : ℝ) :
    Transfer.scales (Transfer.shifted (Transfer.response G P L (values n m U)) β) =
      Transfer.scales (Transfer.shifted (fun t y => ∫⁻ z, ‖shiftTable n m G P L U t y z‖ₑ) β) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine congrArg (· * ENNReal.ofReal t⁻¹) (lintegral_congr fun y => ?_)
  exact congrArg (· * ENNReal.ofReal (Heat.density β t y))
    (lintegral_congr fun z => shiftTable_eq n m G P L U ht y z)

/-- The finite-graph estimates use unit-bounded multipliers. Divide by the
same constant at every vertex, including unselected ones. -/
def unitShiftMask (n m : ℕ) (P : Set V) (t p : ℝ) (i : V) (a : Fin (m+2)) : ℝ :=
  shiftMask n m P t p i a / Real.sqrt ((2:ℕ):ℝ)

omit [Fintype V] [DecidableEq V] in
theorem unitShiftMask_bound (n m : ℕ) (P : Set V) {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (a : Fin (m+2)) :
    |unitShiftMask n m P t p i a| ≤ 1 := by
  rw [unitShiftMask, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (by positivity),
    one_mul]
  exact shiftMask_bound n m P ht p i a

omit [Fintype V] [DecidableEq V] in
theorem unitShiftMask_cancel (n m : ℕ) {P : Set V} {t : ℝ} (ht : 0 < t)
    (p : ℝ) (i : V) (hi : i ∈ P) :
    ∑ a, shiftMass n m t p a * unitShiftMask n m P t p i a = 0 := by
  simp_rw [unitShiftMask, ← mul_div_assoc]
  rw [← Finset.sum_div, shiftMask_cancel n m ht p i hi, zero_div]

def unitShiftTable (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : ℝ) (y : V → ℝ) (z : Plane) : ℂ :=
  Atom.total G (fun i => shiftMass n m t (L i z + y i))
    (fun i a => (unitShiftMask n m P t (L i z + y i) i a : ℂ))
    (fun e a => pad m (U e) a.1 a.2)

theorem shiftTable_unit (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (t : ℝ) (y : V → ℝ) (z : Plane) :
    shiftTable n m G P L U t y z =
      (Real.sqrt 2 : ℂ)^Fintype.card V * unitShiftTable n m G P L U t y z := by
  unfold shiftTable unitShiftTable Atom.total
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  dsimp only
  rw [unitShiftMask, Nat.cast_ofNat, Complex.ofReal_div, mul_left_comm, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]

theorem unitShiftTable_scales (n m : ℕ) (G : Graph V E) (P : Set V) (L : Forms V)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (β : ℝ) :
    Transfer.scales (Transfer.shifted (Transfer.response G P L (values n m U)) β) =
      ENNReal.ofReal (Real.sqrt 2 ^ Fintype.card V) *
        Transfer.scales (Transfer.shifted (fun t y => ∫⁻ z, ‖unitShiftTable n m G P L U t y z‖ₑ) β) := by
  rw [shiftTable_scales, Transfer.scales, Transfer.scales,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc]
  refine congrArg (· * ENNReal.ofReal t⁻¹) ?_
  rw [Transfer.shifted, Transfer.shifted, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc]
  refine congrArg (· * ENNReal.ofReal (Heat.density β t y)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  rw [shiftTable_unit, enorm_mul, ← ofReal_norm, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]


section Parameters

omit [Fintype V] [DecidableEq V]

private theorem fibre_measurable (n m : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (a : Fin (m+2)) :
    Measurable (fun u : ℝ × ℝ => ∫ x, fibre n m (f u.1) u.2 a x) := by
  let s := (fun u : (ℝ × ℝ) × ℝ => symbol n m u.2) ⁻¹' {a}
  have hs : MeasurableSet s := (symbol_measurable n m).comp measurable_snd
    (measurableSet_singleton a)
  have he : Measurable (s.indicator fun u : (ℝ × ℝ) × ℝ => f u.1.1 (u.2 - u.1.2)) :=
    (hf.comp (measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd))).indicator hs
  have hh (t p x : ℝ) : s.indicator (fun u => f u.1.1 (u.2 - u.1.2)) ((t,p),x) =
      fibre n m (f t) p a x := by
    by_cases h : symbol n m x = a <;> simp [s, fibre, h]
  simpa only [hh] using he.stronglyMeasurable.integral_prod_right'.measurable

theorem shiftMass_measurable (n m : ℕ) (a : Fin (m+2)) :
    Measurable (fun u : ℝ × ℝ => shiftMass n m u.1 u.2 a) := by
  apply fibre_measurable n m (f := fun t => Heat.g (2*t^2)) _ a
  unfold Function.uncurry Heat.g
  fun_prop

theorem shiftWeight_measurable (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2)) :
    Measurable (fun u : ℝ × ℝ => shiftWeight n m P u.1 u.2 i a) := by
  apply fibre_measurable n m (f := fun t => shiftFactor P t i) _ a
  have hh (t x : ℝ) : Heat.h (t^2) x = Real.sqrt (t^2) * (-x / t^2 * Heat.g (t^2) x) := by
    by_cases h : t = 0
    · simp [Heat.h, h]
    rw [Heat.h, (Heat.g_spatial (sq_pos_of_ne_zero h) _).deriv]
  unfold Function.uncurry shiftFactor
  by_cases hi : i ∈ P
  · simp only [ite_eq_left hi, hh, Heat.g]
    fun_prop
  · simp only [ite_eq_right hi, Heat.g]
    fun_prop

theorem shiftMask_measurable (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2)) :
    Measurable (fun u : ℝ × ℝ => shiftMask n m P u.1 u.2 i a) := by
  by_cases hi : i ∈ P
  · simp only [shiftMask, ite_eq_left hi]
    exact (shiftWeight_measurable n m P i a).div (shiftMass_measurable n m a)
  · simp only [shiftMask, ite_eq_right hi]
    exact measurable_const

theorem unitShiftMask_measurable (n m : ℕ) (P : Set V) (i : V) (a : Fin (m+2)) :
    Measurable (fun u : ℝ × ℝ => unitShiftMask n m P u.1 u.2 i a) :=
  (shiftMask_measurable n m P i a).div_const _

end Parameters

end Entangled.ContinuousGrid
