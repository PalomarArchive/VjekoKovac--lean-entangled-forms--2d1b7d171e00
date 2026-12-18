module

public import Entangled.ShiftDecay
public import Entangled.ShiftCells
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Testing the spatial expansion on bounded inputs

In §6.3 the expansion of a Schwartz kernel precedes the insertion of the
graph product. We isolate the spatial identity from the graph data, bound
each convolution in L¹, and justify the two integrations and the series
after multiplication by a bounded measurable function.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory Set

variable {V : Type} [Fintype V]

/-- The kernel identity in §6.3 on vertex space. The coefficients include
the dilation and its Jacobian. No graph, input functions, or center forms
occur in this predicate. -/
def SpatialSeries (P : Set V) (φ : Family V) (A : ℕ) (K : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ᵐ z ∂volume,
    ∃ b : ℕ → (V → ℝ) → ℂ,
      (∀ j, Measurable (b j)) ∧
      (∀ j y, ‖b j y‖ ≤ K * ((1:ℝ)/2)^j * taper A (partScale j T) y) ∧
      ∀ᵐ x ∂volume,
        HasSum (fun j => ∫ y, b j y * (kernel P (partScale j T) (x - y) : ℂ))
          (((T ^ Fintype.card V)⁻¹ : ℝ) • φ z T (T⁻¹ • x))

private theorem kernel_majorant (P : Set V) {t : ℝ} (ht : 0 < t) (x : V → ℝ) :
    ‖(kernel P t x : ℂ)‖ ≤ Real.sqrt 2 ^ Fintype.card V * ∏ i, Heat.g (2*t^2) (x i) := by
  classical
  rw [kernel, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod,
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  exact ContinuousGrid.shiftFactor_bound P ht i (x i)

theorem kernel_complex_integrable (P : Set V) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => (kernel P t x : ℂ)) :=
  (ContinuousGrid.kernel_integrable P ht).ofReal (𝕜 := ℂ)

theorem kernel_norm_integral_le (P : Set V) {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖(kernel P t x : ℂ)‖) ≤ Real.sqrt 2 ^ Fintype.card V := by
  have ih : Integrable (fun x : V → ℝ => ∏ i, Heat.g (2*t^2) (x i)) :=
    Integrable.fintype_prod (μ := fun _ => volume) (f := fun _ => Heat.g (2*t^2))
      fun _ => Heat.g_integrable (by positivity)
  refine (integral_mono (kernel_complex_integrable P ht).norm (ih.const_mul (Real.sqrt 2 ^ Fintype.card V))
    (kernel_majorant P ht)).trans_eq ?_
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (fun _ : V => Heat.g (2*t^2))]
  simp [Heat.g_mass (show 0 < 2*t^2 by positivity)]

private theorem piece_joint_integrable (P : Set V) {t : ℝ} (ht : 0 < t)
    {b : (V → ℝ) → ℂ} (hb : Integrable b) :
    Integrable (fun u : (V → ℝ) × (V → ℝ) =>
      b u.2 * (kernel P t (u.1 - u.2) : ℂ)) (volume.prod volume) :=
  hb.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) (kernel_complex_integrable P ht)

theorem piece_integrable (P : Set V) {t : ℝ} (ht : 0 < t)
    {b : (V → ℝ) → ℂ} (hb : Integrable b) :
    Integrable (fun x => ∫ y, b y * (kernel P t (x-y) : ℂ)) :=
  (piece_joint_integrable P ht hb).integral_prod_left

theorem piece_norm_integral_le (P : Set V) {t : ℝ} (ht : 0 < t)
    {b : (V → ℝ) → ℂ} (hb : Integrable b) :
    (∫ x, ‖∫ y, b y * (kernel P t (x - y) : ℂ)‖) ≤
      (∫ y, ‖b y‖) * (Real.sqrt 2 ^ Fintype.card V) := by
  have hi := piece_joint_integrable P ht hb
  calc
    _ ≤ ∫ x, ∫ y, ‖b y * (kernel P t (x - y) : ℂ)‖ :=
      integral_mono (piece_integrable P ht hb).norm hi.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = (∫ y, ‖b y‖) * (∫ x, ‖(kernel P t x : ℂ)‖) := by
      rw [integral_integral_swap hi.norm]
      simp_rw [norm_mul, integral_const_mul,
        integral_sub_right_eq_self (fun x => ‖(kernel P t x : ℂ)‖), integral_mul_const]
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernel_norm_integral_le P ht)
      (integral_nonneg (fun _ => norm_nonneg _))

/-- Pair a single convolution with a bounded test function. Fubini gives
the stated order of integrations, including integrability in the shift. -/
theorem pair_piece (P : Set V) {t : ℝ} (ht : 0 < t)
    {b f : (V → ℝ) → ℂ} (hb : Integrable b)
    (hm : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun y => b y * ∫ x, f x * (kernel P t (x-y) : ℂ)) ∧
    (∫ y, b y * ∫ x, f x * (kernel P t (x-y) : ℂ)) =
      ∫ x, f x * ∫ y, b y * (kernel P t (x-y) : ℂ) := by
  let I (x y : V → ℝ) := f x * (b y * (kernel P t (x-y) : ℂ))
  have hi : Integrable (Function.uncurry I) (volume.prod volume) :=
    (piece_joint_integrable P ht hb).bdd_mul
      (hm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun u => hf u.1)
  have he (y : V → ℝ) :
      b y * (∫ x, f x * (kernel P t (x-y) : ℂ)) = ∫ x, I x y := by
    simp_rw [I, mul_left_comm (f _) (b y), integral_const_mul]
  simp_rw [he]
  refine ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans ?_⟩
  simp_rw [I, integral_const_mul]

/-- Test the spatial kernel series by any bounded measurable multiplier.
The estimate of the sum of L¹ norms is uniform over this class. -/
theorem pair_series (P : Set V) {T : ℝ} (hT : 0 < T)
    {b : ℕ → (V → ℝ) → ℂ} (hi : ∀ j, Integrable (b j))
    (hs : Summable (fun j => ∫ y, ‖b j y‖))
    {f k : (V → ℝ) → ℂ} (hm : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hk : ∀ᵐ x ∂volume,
      HasSum (fun j => ∫ y, b j y * (kernel P (partScale j T) (x - y) : ℂ)) (k x)) :
    HasSum (fun j => ∫ y, b j y * ∫ x, f x * (kernel P (partScale j T) (x - y) : ℂ))
      (∫ x, f x * k x) := by
  let p (j : ℕ) (x : V → ℝ) := ∫ y, b j y * (kernel P (partScale j T) (x-y) : ℂ)
  have hp (j : ℕ) : Integrable (p j) := piece_integrable P (partScale_pos j hT) (hi j)
  have hi' (j : ℕ) : Integrable (fun x => f x * p j x) :=
    (hp j).bdd_mul hm.aestronglyMeasurable (ae_of_all _ hf)
  have hs' : Summable (fun j => ∫ x, ‖f x * p j x‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun x => norm_nonneg _)
      ?_ (hs.mul_right (Real.sqrt 2 ^ Fintype.card V))
    intro j
    refine le_trans (integral_mono (hi' j).norm (hp j).norm ?_)
      (piece_norm_integral_le P (partScale_pos j hT) (hi j))
    intro x
    exact (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (hf x))
  have he : (∫ x, f x * k x) = ∫ x, ∑' j, f x * p j x := by
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    exact (hx.mul_left (f x)).tsum_eq.symm
  rw [he]
  simp_rw [fun j => (pair_piece P (partScale_pos j hT) (hi j) hm hf).2]
  exact hasSum_integral_of_summable_integral_norm hi' hs'

/-- For bounded measurable edge functions, an expansion of the unshifted
kernel on vertex space suffices for the integrated expansion. The
translation is performed at fixed center and scale. -/
theorem expansion_of_spatialSeries {E : Type} [Fintype E]
    (G : Graph V E) (P : Set V) (L : Forms V) (φ : Family V)
    (F : E → Plane → ℂ) (hm : ∀ e, Measurable (F e)) (hF : ∀ e u, ‖F e u‖ ≤ 1)
    {A : ℕ} (hA : 0 < A) {K : ℝ} (hK : 0 ≤ K) (hs : SpatialSeries P φ A K) :
    Expansion G P L φ F A K := by
  have mg : Measurable (graphProduct G F) := by
    unfold graphProduct
    exact Finset.measurable_fun_prod _ fun e _ => (hm e).comp (measurable_edge G e)
  have hg (x : V → ℝ) : ‖graphProduct G F x‖ ≤ 1 := by
    rw [graphProduct, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun e _ => hF e _)
  intro T hT
  filter_upwards [hs T hT] with z hz
  obtain ⟨b, mb, hb, hx⟩ := hz
  obtain ⟨hi, hsum⟩ := summable_of_taper hA hT hK mb hb
  let f (x : V → ℝ) := graphProduct G F (x + center L z)
  have mf : Measurable f := mg.comp (measurable_id.add_const _)
  have hf (x : V → ℝ) : ‖f x‖ ≤ 1 := hg _
  have he (j : ℕ) (y : V → ℝ) :
      (∫ x, shiftedForm G P L F (partScale j T) y z x) =
        ∫ x, f x * (kernel P (partScale j T) (x-y) : ℂ) := by
    rw [← integral_add_right_eq_self (shiftedForm G P L F (partScale j T) y z) (center L z)]
    simp only [shiftedForm, add_sub_cancel_right, f]
  refine ⟨?_, b, hb, ?_, ?_, ?_⟩
  · have hh := (integrable_comp_smul_iff volume (φ z T) (inv_ne_zero hT.ne')).mpr
      (φ z T).integrable
    exact (((hh.comp_sub_right (center L z)).bdd_mul mg.aestronglyMeasurable
      (ae_of_all _ hg)).smul ((T ^ Fintype.card V)⁻¹ : ℝ))
  · intro j
    filter_upwards with y
    have hh := kernel_complex_integrable P (partScale_pos j hT)
    exact ((hh.comp_sub_right y).comp_sub_right (center L z)).bdd_mul
      mg.aestronglyMeasurable (ae_of_all _ hg)
  · intro j
    simp_rw [he]
    exact (pair_piece P (partScale_pos j hT) (hi j) mf hf).1
  · let k (x : V → ℝ) := ((T ^ Fintype.card V)⁻¹ : ℝ) • φ z T (T⁻¹ • x)
    have hloc : (∫ x, localForm G L φ F z T x) = ∫ x, f x * k x := by
      rw [← integral_add_right_eq_self (localForm G L φ F z T) (center L z)]
      simp only [localForm, add_sub_cancel_right, f, k, mul_smul_comm]
    simp_rw [he, hloc]
    exact pair_series P hT hi hsum mf hf hx

end Entangled.Transfer
