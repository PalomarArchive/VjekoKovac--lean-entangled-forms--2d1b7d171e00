module

public import Entangled.Heat
public import Entangled.Summation
public import Entangled.Parameters

@[expose] public section

/-!
# Positive summation for the passage to general kernels

Section 6.3, after taking absolute values in the shift variable. All integrals
of nonnegative quantities use the extended nonnegative reals. The estimates
permit arbitrary measurable dependence on the original center and scale
through common bounds for the inverse Fourier coefficients.
-/

noncomputable section
namespace Entangled.Transfer

open MeasureTheory Set
open scoped ENNReal

def scales (f : ℝ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), f t * ENNReal.ofReal t⁻¹

/-- Dilation of the positive scale axis preserves the measure `dt/t`. -/
theorem scales_rescale (f : ℝ → ℝ≥0∞) (hf : Measurable f) {c : ℝ} (hc : 0 < c) :
    scales (fun t => f (c*t)) = scales f := by
  have he : (fun t => c*t) ⁻¹' Ioi 0 = Ioi 0 := by
    ext x
    simp [hc]
  unfold scales
  conv_rhs => rw [← Real.smul_map_volume_mul_left hc.ne']
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, abs_of_pos hc,
    setLIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hc.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne',
    one_mul]

def partition (f : ℝ → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (((1:ℝ)/2)^j) * f (((1:ℝ)/2)^j * T)

/-- Exact summation of the dyadic dilates, including the low frequency term. -/
theorem scales_partition (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    scales (partition f) = 2 * scales f := by
  have geom : (∑' j : ℕ, ENNReal.ofReal (((1:ℝ)/2)^j)) = 2 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) frequency_cost.summable,
      frequency_cost.tsum_eq]
    norm_num
  have h (j : ℕ) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((1:ℝ)/2)^j) * f (((1:ℝ)/2)^j * t) *
        ENNReal.ofReal t⁻¹) = ENNReal.ofReal (((1:ℝ)/2)^j) * scales f := by
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact congrArg (_ * ·) (scales_rescale f hf (c := ((1:ℝ)/2)^j) (by positivity))
  unfold scales partition
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun _ => by fun_prop)]
  simp_rw [h, ENNReal.tsum_mul_right, geom]
  rfl

variable {V : Type} [Fintype V]

/-- Integrate a nonnegative response with respect to the shifted Gaussian.
The outer scale integration only uses `β > 1`. -/
def shifted (r : ℝ → (V → ℝ) → ℝ≥0∞) (β t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, r t y * ENNReal.ofReal (Heat.density β t y)

theorem shifted_measurable (r : ℝ → (V → ℝ) → ℝ≥0∞) (hr : Measurable (Function.uncurry r)) :
    Measurable (Function.uncurry (shifted r)) := by
  unfold Function.uncurry shifted
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  refine Measurable.mul (hr.comp (measurable_fst.snd.prodMk measurable_snd)) ?_
  unfold Heat.density Heat.g
  fun_prop

def mix (A : ℕ) (r : ℝ → (V → ℝ) → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ β in Ioi (1:ℝ), ENNReal.ofReal (β ^ (-(A:ℝ)) / β) * shifted r β t

theorem mix_measurable (A : ℕ) (r : ℝ → (V → ℝ) → ℝ≥0∞) (hr : Measurable (Function.uncurry r)) :
    Measurable (mix A r) := by
  unfold mix
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  exact Measurable.mul (by fun_prop) ((shifted_measurable r hr).comp measurable_swap)

/-- Tonelli interchanges scale and variance. The bound is explicit for
every integer `A > C ≥ 0`, even when `C` is nonintegral. -/
theorem scales_mix (A : ℕ) (C : ℝ) (hC : 0 ≤ C) (hA : C < A)
    (r : ℝ → (V → ℝ) → ℝ≥0∞) (hr : Measurable (Function.uncurry r)) (N : ℝ≥0∞)
    (hgauss : ∀ β : ℝ, 1 < β → scales (shifted r β) ≤ ENNReal.ofReal ((1+β)^C) * N) :
    scales (mix A r) ≤ ENNReal.ofReal ((2:ℝ)^C / (A-C)) * N := by
  let w (β : ℝ) := ENNReal.ofReal (β ^ (-(A:ℝ)) / β)
  have hw : Measurable w := by unfold w; fun_prop
  have hsum : (∫⁻ β in Ioi (1:ℝ), w β * ENNReal.ofReal ((1+β)^C)) ≤
      ENNReal.ofReal ((2:ℝ)^C / (A-C)) := by
    obtain ⟨hi,hb⟩ := variance_cost A C hC hA
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hb)
    rw [ofReal_integral_eq_lintegral_ofReal hi]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun β hβ => ?_
      have hp : 0 < β := zero_lt_one.trans hβ
      unfold w
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
      have hp : 0 < β := zero_lt_one.trans hβ
      exact show 0 ≤ β ^ (-(A:ℝ)) * (1+β)^C / β by positivity
  calc
    _ = ∫⁻ t in Ioi (0:ℝ), ∫⁻ β in Ioi (1:ℝ),
        w β * (shifted r β t * ENNReal.ofReal t⁻¹) := by
      refine lintegral_congr fun t => ?_
      unfold mix
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      simp only [w, mul_assoc]
    _ = ∫⁻ β in Ioi (1:ℝ), w β * scales (shifted r β) := by
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun β => ?_
        rw [lintegral_const_mul' _ _ (show w β ≠ ∞ from ENNReal.ofReal_ne_top)]
        rfl
      · apply Measurable.aemeasurable
        exact (hw.comp measurable_snd).mul
          (((shifted_measurable r hr).comp measurable_swap).mul (by fun_prop))
    _ ≤ ∫⁻ β in Ioi (1:ℝ), w β * ENNReal.ofReal ((1+β)^C) * N := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
      rw [mul_assoc]
      exact mul_le_mul_right (hgauss β hβ) _
    _ ≤ _ := by
      rw [lintegral_mul_const _ (by fun_prop)]
      exact mul_le_mul_left hsum _

/-- A fixed normalization of the coefficient majorant. The prefactor can be
absorbed in the common upper bound for the inverse Fourier coefficients. -/
def taper (A : ℕ) (t : ℝ) (y : V → ℝ) : ℝ :=
  Heat.windowConstant ^ Fintype.card V /
    (2 ^ (A + 1) * t ^ Fintype.card V * (1 + ‖y‖ / t) ^ (2 * A + Fintype.card V))

def decayCost (A : ℕ) (r : ℝ → (V → ℝ) → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, r t y * ENNReal.ofReal (taper A t y)

/-- Average over the shifts before applying the shifted Gaussian estimate.
This is where the polynomial decay majorant is replaced by a Gaussian mixture. -/
theorem decayCost_le_mix {A : ℕ} (hA : 0 < A) (r : ℝ → (V → ℝ) → ℝ≥0∞)
    (hr : Measurable (Function.uncurry r)) {t : ℝ} (ht : 0 < t) :
    decayCost A r t ≤ mix A r t := by
  have hr' : Measurable (r t) := hr.comp (measurable_const.prodMk measurable_id)
  calc
    _ ≤ ∫⁻ y, ∫⁻ β in Ioi (1:ℝ), r t y * ENNReal.ofReal (Heat.mixture A t y β) := by
      refine lintegral_mono fun y => ?_
      have hm : Measurable (fun β => ENNReal.ofReal (Heat.mixture A t y β)) := by
        unfold Heat.mixture Heat.g
        fun_prop
      rw [lintegral_const_mul _ hm, ← ofReal_integral_eq_lintegral_ofReal
        (Heat.mixture_integrable hA ht y)]
      · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Heat.mixture_dominates hA ht y)) _
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
        exact Heat.mixture_nonneg A ht y (zero_lt_one.trans hβ)
    _ = mix A r t := by
      rw [lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Ioi fun β hβ => ?_
        have hb : 0 < β := zero_lt_one.trans hβ
        unfold shifted
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        unfold Heat.mixture Heat.density
        rw [Real.rpow_neg hb.le, Real.rpow_natCast, pow_succ]
        ring
      · apply Measurable.aemeasurable
        unfold Function.uncurry Heat.mixture Heat.g
        fun_prop

/-- Summation of all positive pieces. A single bound on the Gaussian
response and a pointwise-in-scale bound by the decaying coefficients suffice.
The coefficient `2` comes from summing all dyadic pieces, including `j = 0`. -/
theorem positive_transfer (A : ℕ) (C : ℝ) (hC : 0 ≤ C) (hA : C < A)
    (r : ℝ → (V → ℝ) → ℝ≥0∞) (hr : Measurable (Function.uncurry r))
    (N K : ℝ≥0∞) (f : ℝ → ℝ≥0∞)
    (hgauss : ∀ β : ℝ, 1 < β → scales (shifted r β) ≤ ENNReal.ofReal ((1+β)^C) * N)
    (hdec : ∀ T : ℝ, 0 < T → f T ≤ K * partition (decayCost A r) T) :
    scales f ≤ K * (2 * (ENNReal.ofReal ((2:ℝ)^C / (A-C)) * N)) := by
  have ha : 0 < A := by exact_mod_cast hC.trans_lt hA
  have hm := mix_measurable A r hr
  have hpart : Measurable (partition (mix A r)) := by
    unfold partition
    apply Measurable.tsum
    intro j
    fun_prop
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), K * (partition (mix A r) t * ENNReal.ofReal t⁻¹) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← mul_assoc]
      have hp : 0 < t := ht
      exact mul_le_mul_left ((hdec t ht).trans (mul_le_mul_right
        (ENNReal.tsum_le_tsum fun j => mul_le_mul_right
          (decayCost_le_mix ha r hr (by positivity)) _) _)) _
    _ = K * scales (partition (mix A r)) := lintegral_const_mul K (by fun_prop)
    _ ≤ _ := by
      rw [scales_partition _ hm]
      exact mul_le_mul_right (mul_le_mul_right (scales_mix A C hC hA r hr N hgauss) _) _

section GraphForms
variable {E : Type} [Fintype E]

open Classical

/-- The selected odd Gaussians and the unselected even Gaussians, with the
two variances from Proposition 3. -/
def kernel (P : Set V) (t : ℝ) (x : V → ℝ) : ℝ :=
  ∏ i, if i ∈ P then Heat.h (t^2) (x i) else Heat.g (2*t^2) (x i)

theorem measurable_kernel (P : Set V) : Measurable (Function.uncurry (kernel P)) := by
  have hh (t v : ℝ) : Heat.h (t^2) v = Real.sqrt (t^2) * (-v / t^2 * Heat.g (t^2) v) := by
    by_cases h : t = 0
    · simp [Heat.h, h]
    rw [Heat.h, (Heat.g_spatial (sq_pos_of_ne_zero h) _).deriv]
  unfold Function.uncurry kernel
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  by_cases hi : i ∈ P
  · simp only [ite_eq_left hi, hh, Heat.g]
    fun_prop
  · simp only [ite_eq_right hi, Heat.g]
    fun_prop

def shiftedForm (G : Graph V E) (P : Set V) (L : Forms V) (F : E → Plane → ℂ)
    (t : ℝ) (y : V → ℝ) (z : Plane) (x : V → ℝ) : ℂ :=
  graphProduct G F x * (kernel P t (x - center L z - y) : ℂ)

def localResponse (G : Graph V E) (P : Set V) (L : Forms V) (F : E → Plane → ℂ)
    (t : ℝ) (y : V → ℝ) (z : Plane) : ℝ≥0∞ :=
  absIntegral volume (shiftedForm G P L F t y z)

def response (G : Graph V E) (P : Set V) (L : Forms V) (F : E → Plane → ℂ)
    (t : ℝ) (y : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ z, localResponse G P L F t y z

private theorem measurable_abs_product {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (μ : Measure X) [SFinite μ] (a : X → ℂ) (ha : AEStronglyMeasurable a μ)
    (b : U → X → ℂ) (hb : Measurable (Function.uncurry b)) :
    Measurable (fun u => absIntegral μ (fun x => a x * b u x)) := by
  let f (u : U) (x : X) := ha.mk a x * b u x
  have he (u : U) : absIntegral μ (fun x => a x * b u x) = absIntegral μ (f u) := by
    have hu : (fun x => a x * b u x) =ᵐ[μ] f u := by
      filter_upwards [ha.ae_eq_mk] with x hx
      simp only [f, hx]
    unfold absIntegral
    rw [integrable_congr hu, integral_congr_ae hu]
  simp_rw [he]
  exact measurable_absIntegral μ f ((ha.stronglyMeasurable_mk.measurable.comp measurable_snd).mul hb)

omit [Fintype V] in
private theorem measurable_shift_arg (L : Forms V) :
    Measurable (fun z : ((ℝ × (V → ℝ)) × Plane) × (V → ℝ) =>
      (z.1.1.1, z.2 - center L z.1.2 - z.1.1.2)) := by
  have hc := measurable_center L
  fun_prop

private theorem measurable_kernel_value (P : Set V) (L : Forms V) :
    Measurable (Function.uncurry (fun u : (ℝ × (V → ℝ)) × Plane =>
      fun x : V → ℝ => (kernel P u.1.1 (x - center L u.2 - u.1.2) : ℂ))) :=
  by
    have hb := Complex.continuous_ofReal.measurable.comp ((measurable_kernel P).comp (measurable_shift_arg L))
    simp only [Function.comp_def, Function.uncurry] at hb ⊢
    exact hb

theorem measurable_localResponse (G : Graph V E) (P : Set V) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume) :
    Measurable (fun u : (ℝ × (V → ℝ)) × Plane => localResponse G P L F u.1.1 u.1.2 u.2) := by
  let b (u : (ℝ × (V → ℝ)) × Plane) (x : V → ℝ) :=
    (kernel P u.1.1 (x - center L u.2 - u.1.2) : ℂ)
  have hb : Measurable (Function.uncurry b) := measurable_kernel_value P L
  unfold localResponse shiftedForm
  exact measurable_abs_product volume (graphProduct G F) (graphProduct_aesm G L ht F hF) b hb

theorem measurable_response (G : Graph V E) (P : Set V) (L : Forms V) (ht : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume) :
    Measurable (Function.uncurry (response G P L F)) :=
  (measurable_localResponse G P L ht F hF).lintegral_prod_right'

/-- The scale of piece `j`. -/
def partScale (j : ℕ) (T : ℝ) : ℝ := ((1:ℝ)/2)^j * T

/-- The explicit remaining expansion hypothesis. The coefficients may depend
on the center and scale and need only satisfy a uniform decay estimate.
In the paper they are the rescaled inverse Fourier transforms of the
functions `bⱼ`. Integrability is required at every use of a Bochner integral. -/
def Expansion (G : Graph V E) (P : Set V) (L : Forms V) (φ : Family V)
    (F : E → Plane → ℂ) (A : ℕ) (K : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᵐ z ∂volume,
    Integrable (localForm G L φ F z T) volume ∧
    ∃ b : ℕ → (V → ℝ) → ℂ,
      (∀ j y, ‖b j y‖ ≤ K * ((1:ℝ)/2)^j * taper A (partScale j T) y) ∧
      (∀ j, ∀ᵐ y ∂volume, Integrable (shiftedForm G P L F (partScale j T) y z) volume) ∧
      (∀ j, Integrable (fun y => b j y * ∫ x, shiftedForm G P L F (partScale j T) y z x)
        volume) ∧
      HasSum (fun j => ∫ y, b j y * ∫ x, shiftedForm G P L F (partScale j T) y z x)
        (∫ x, localForm G L φ F z T x)

theorem expansion_bound (G : Graph V E) (P : Set V) (L : Forms V) (hL : Transverse G L)
    {p : E → ℝ} (F : E → Plane → ℂ) (hF : Inputs p F volume) (φ : Family V)
    {A : ℕ} {K : ℝ} (hK : 0 ≤ K) (h : Expansion G P L φ F A K) (T : ℝ) (ht : 0 < T) :
    scaleCost G L φ F T ≤ ENNReal.ofReal K * partition (decayCost A (response G P L F)) T := by
  let c (j : ℕ) := ENNReal.ofReal K * ENNReal.ofReal (((1:ℝ)/2)^j)
  let W (j : ℕ) (z : Plane) (y : V → ℝ) :=
    localResponse G P L F (partScale j T) y z * ENNReal.ofReal (taper A (partScale j T) y)
  have hw (j : ℕ) : Measurable (Function.uncurry (W j)) := by
    have hw' : Measurable (fun u : Plane × (V → ℝ) => ((partScale j T, u.2),u.1)) := by
      fun_prop
    have hm : Measurable (fun u : Plane × (V → ℝ) =>
        ENNReal.ofReal (taper A (partScale j T) u.2)) := by
      unfold taper
      fun_prop
    exact ((measurable_localResponse G P L hL F hF).comp hw').mul hm
  calc
    _ ≤ ∫⁻ z, ∑' j, c j * ∫⁻ y, W j z y := by
      refine lintegral_mono_ae ?_
      filter_upwards [h T ht] with z hz
      obtain ⟨hl, b, hb, hi, _, hs⟩ := hz
      rw [absIntegral, ite_eq_left hl, ← hs.tsum_eq]
      refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun j => ?_)
      rw [← lintegral_const_mul' _ _ (show c j ≠ ∞ from
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [hi j] with y hy
      unfold W localResponse absIntegral
      rw [ite_eq_left hy, enorm_mul, ← ofReal_norm]
      refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb j y)) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK]
      unfold c
      ac_rfl
    _ = ∑' j, c j * decayCost A (response G P L F) (partScale j T) := by
      rw [lintegral_tsum (f := fun j z => c j * ∫⁻ y, W j z y)
        (fun j => (measurable_const.mul (hw j).lintegral_prod_right).aemeasurable)]
      refine tsum_congr fun j => ?_
      rw [lintegral_const_mul _ (hw j).lintegral_prod_right, lintegral_lintegral_swap (hw j).aemeasurable]
      apply congrArg (c j * ·)
      refine lintegral_congr fun y => ?_
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      simp only [c, partScale, partition, mul_assoc, ENNReal.tsum_mul_left]

/-- Conditional reduction of the full continuous target. The two independent
inputs are the Gaussian estimate in Proposition 3 (needed here only for
`β > 1`) and a uniform expansion at the integrand level. Neither is asserted
by this reduction. The order of the seminorms is fixed before the choice of
the bound, selection, family and inputs. -/
theorem continuous_of_gaussian_and_expansion [DecidableEq V]
    (G : Graph V E) (L : Forms V) (p : E → ℝ)
    (hgauss : Transverse G L → Holder p →
      ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ P : Set V, Selected G P →
        ∀ F : E → Plane → ℂ, Inputs p F volume → ∀ β : ℝ, 1 < β →
        scales (shifted (response G P L F) β) ≤
          ENNReal.ofReal ((1+β)^C) * (ENNReal.ofReal M * normProduct p F volume))
    (hseries : Transverse G L → Holder p →
      ∀ A : ℕ, 0 < A → ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ, 0 ≤ K ∧
        ∀ P : Set V, Selected G P → ∀ φ : Family V, Admissible P φ → Controlled φ d B →
          ∀ F : E → Plane → ℂ, Inputs p F volume → Expansion G P L φ F A K) :
    TheoremTwo G L p := by
  intro ht hp
  obtain ⟨C,M,hC,hM,hg⟩ := hgauss ht hp
  obtain ⟨A,hA⟩ := exists_nat_gt C
  have ha : 0 < A := by exact_mod_cast hC.trans_lt hA
  obtain ⟨d,hd⟩ := hseries ht hp A ha
  refine ⟨d, ?_⟩
  intro B hB
  obtain ⟨K,hK,hs⟩ := hd B hB
  have hpos : 0 < (A:ℝ)-C := sub_pos.mpr hA
  refine ⟨K * (2 * ((2:ℝ)^C / (A-C) * M)), by positivity, ?_⟩
  intro P hP φ had hc F hF
  have hex := hs P hP φ had hc F hF
  refine (positive_transfer A C hC hA _ (measurable_response G P L ht F hF) _
    (ENNReal.ofReal K) (scaleCost G L φ F) (hg P hP F hF)
      (expansion_bound G P L ht F hF φ hK hex)).trans_eq ?_
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul' hM]
  norm_num
  simp only [mul_assoc]

end GraphForms
end Entangled.Transfer
