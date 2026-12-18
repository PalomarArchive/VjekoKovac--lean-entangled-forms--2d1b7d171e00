module

public import Entangled.Transfer
public import Entangled.PiFourier

/-!
# Rescaling the inverse Fourier coefficients in §6.3

The hypothesis on the unscaled functions is needed at just one decay order.
The scale changes in both directions are exact, so there is no loss from
the size of the original scale or the number of frequency pieces.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open MeasureTheory
variable {V : Type} [Fintype V]

theorem partScale_pos (j : ℕ) {T : ℝ} (hT : 0 < T) : 0 < partScale j T := by
  unfold partScale
  positivity

theorem taper_nonneg (A : ℕ) {t : ℝ} (ht : 0 < t) (y : V → ℝ) :
    0 ≤ taper A t y := by
  have hw := Heat.windowConstant_pos
  unfold taper
  positivity

theorem taper_dilate (A : ℕ) {t : ℝ} (ht : 0 < t) (y : V → ℝ) :
    taper A t y = (t ^ Fintype.card V)⁻¹ * taper A 1 (t⁻¹ • y) := by
  simp only [taper, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    mul_comm t⁻¹ ‖y‖, ← div_eq_mul_inv, one_pow, mul_one, div_one]
  ring

theorem taper_integrable (V : Type) [Fintype V] {A : ℕ} (hA : 0 < A)
    {t : ℝ} (ht : 0 < t) : Integrable (taper (V := V) A t) := by
  let k := 2 * A + Fintype.card V
  have hd : (Module.finrank ℝ (V → ℝ) : ℝ) < (k : ℝ) := by
    rw [Module.finrank_pi]
    exact_mod_cast show Fintype.card V < k by unfold k; omega
  have hi : Integrable (taper (V := V) A 1) := by
    have he : taper (V := V) A 1 = fun y : V → ℝ =>
        Heat.windowConstant ^ Fintype.card V / 2 ^ (A + 1) * (1 + ‖y‖) ^ (-(k : ℝ)) := by
      funext y
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      simp only [taper, k, one_pow, mul_one, div_one]
      ring
    rw [he]
    exact (integrable_one_add_norm hd).const_mul _
  have he : taper (V := V) A t =
      fun y : V → ℝ => (t ^ Fintype.card V)⁻¹ * taper A 1 (t⁻¹ • y) :=
    funext (taper_dilate A ht)
  rw [he]
  exact ((integrable_comp_smul_iff volume (taper A 1) (inv_ne_zero ht.ne')).mpr hi).const_mul _

/-- The integral of the coefficient majorant is uniform over all scales. -/
theorem integral_taper (V : Type) [Fintype V] (A : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ y : V → ℝ, taper A t y) = ∫ y : V → ℝ, taper A 1 y := by
  simp_rw [taper_dilate A ht]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (taper A 1) ht.le,
    Module.finrank_pi, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]

/-- Every measurable coefficient sequence satisfying the pointwise estimate
required in the transfer has summable L¹ norms. -/
theorem summable_of_taper {A : ℕ} (hA : 0 < A) {T K : ℝ} (hT : 0 < T) (_hK : 0 ≤ K)
    {b : ℕ → (V → ℝ) → ℂ} (hm : ∀ j, Measurable (b j))
    (hb : ∀ j y, ‖b j y‖ ≤ K * ((1:ℝ)/2)^j * taper A (partScale j T) y) :
    (∀ j, Integrable (b j)) ∧ Summable (fun j => ∫ y, ‖b j y‖) := by
  have ht (j : ℕ) := partScale_pos j hT
  have hi (j : ℕ) :=
    (taper_integrable V hA (ht j)).const_mul (K * ((1:ℝ)/2)^j)
  have hg (j : ℕ) : Integrable (b j) :=
    (hi j).mono' (hm j).aestronglyMeasurable (ae_of_all _ (hb j))
  refine ⟨hg, Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
    ?_ ((frequency_cost.summable.mul_left K).mul_right (∫ y : V → ℝ, taper A 1 y))⟩
  intro j
  refine (integral_mono (hg j).norm (hi j) (hb j)).trans_eq ?_
  rw [integral_const_mul, integral_taper V A (ht j)]

/-- Scale a coefficient in physical space. -/
def rescaledCoeff (T : ℝ) (f : ℕ → (V → ℝ) → ℂ) (j : ℕ) (y : V → ℝ) : ℂ :=
  ((partScale j T) ^ Fintype.card V)⁻¹ • f j ((partScale j T)⁻¹ • y)

theorem measurable_rescaledCoeff (T : ℝ) {f : ℕ → (V → ℝ) → ℂ}
    (hm : ∀ j, Measurable (f j)) (j : ℕ) : Measurable (rescaledCoeff T f j) :=
  ((hm j).comp (measurable_id.const_smul (partScale j T)⁻¹)).const_smul
      ((partScale j T) ^ Fintype.card V)⁻¹

/-- The dilation exactly preserves the L¹ norm of each piece. -/
theorem integral_norm_rescaledCoeff {T : ℝ} (hT : 0 < T) (f : ℕ → (V → ℝ) → ℂ) (j : ℕ) :
    (∫ y, ‖rescaledCoeff T f j y‖) = ∫ y, ‖f j y‖ := by
  have ht := partScale_pos j hT
  simp only [rescaledCoeff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _))]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => ‖f j y‖) ht.le,
    Module.finrank_pi, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ ht.ne')]

/-- Convert the decay constant of the inverse Fourier transforms into the
normalization used in the Gaussian mixture estimate. -/
def taperConstant (V : Type) [Fintype V] (A : ℕ) (C : ℝ) : ℝ :=
  C * 2 ^ (A + 1) / Heat.windowConstant ^ Fintype.card V

theorem taperConstant_nonneg (V : Type) [Fintype V] (A : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ taperConstant V A C := by
  have hw := Heat.windowConstant_pos
  unfold taperConstant
  positivity

/-- It suffices to control the unscaled inverse transforms at the single
order 2A + N. This estimate includes the low frequency piece. -/
theorem rescaledCoeff_bound {A : ℕ} {C T : ℝ} (hT : 0 < T) {f : ℕ → (V → ℝ) → ℂ}
    (hf : ∀ j y, ‖f j y‖ ≤ C * ((1:ℝ)/2)^j / (1 + ‖y‖)^(2*A + Fintype.card V))
    (j : ℕ) (y : V → ℝ) :
    ‖rescaledCoeff T f j y‖ ≤
      taperConstant V A C * ((1:ℝ)/2)^j * taper A (partScale j T) y := by
  have ht := partScale_pos j hT
  rw [rescaledCoeff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos ht _)),
    taper_dilate A ht]
  refine (mul_le_mul_of_nonneg_left (hf j _) (by positivity)).trans_eq ?_
  have hw := Heat.windowConstant_pos
  simp only [taperConstant, taper, one_pow, mul_one, div_one]
  field_simp

open scoped FourierTransform SchwartzMap NNReal

/-- Inverse Fourier transform transported to product coordinates. -/
def piInverse : 𝓢(V → ℝ, ℂ) →L[ℝ] 𝓢(V → ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ).symm ∘L
    FourierTransform.fourierInvCLM ℝ 𝓢(EuclideanSpace ℝ V, ℂ) ∘L
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ)

theorem piFourier_piInverse (g : 𝓢(V → ℝ, ℂ)) (ξ : V → ℝ) :
    piFourier (piInverse g) ξ = g ξ := by
  let G : 𝓢(EuclideanSpace ℝ V, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (EuclideanSpace.equiv V ℝ) g
  change 𝓕 (⇑(𝓕⁻ G : 𝓢(EuclideanSpace ℝ V, ℂ))) (WithLp.toLp 2 ξ) = _
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Uniform radial decay for the inverse Fourier transform needs only
finitely many derivative and weight orders of the symbol. -/
theorem piInverse_finite_order (V : Type) [Fintype V] (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n f ≤ B) →
      ∀ y, ‖piInverse f y‖ ≤ C * B / (1 + ‖y‖)^M := by
  let p := schwartzSeminormFamily ℝ (V → ℝ) ℂ
  have hp := schwartz_withSeminorms ℝ (V → ℝ) ℂ
  let q := (Finset.Iic (M,0)).sup p
  have hq : Continuous q :=
    Seminorm.continuous_finsetSup fun i _ => hp.continuous_seminorm i
  obtain ⟨s, c, _, hc⟩ := Seminorm.bound_of_continuous hp
    (q.comp (piInverse (V := V)).toLinearMap) (hq.comp piInverse.continuous)
  let d := s.sup (fun i => max i.1 i.2)
  refine ⟨d, 2^M * (c : ℝ), by positivity, ?_⟩
  intro f B hB hf y
  have hs : s.sup p f ≤ B := by
    refine Seminorm.finset_sup_apply_le hB ?_
    intro i hi
    have hl : max i.1 i.2 ≤ d := Finset.le_sup (f := fun i => max i.1 i.2) hi
    exact hf _ (le_trans (le_max_left _ _) hl) _ (le_trans (le_max_right _ _) hl)
  have hc' : q (piInverse f) ≤ (c : ℝ) * B := by
    refine (Seminorm.le_def.mp hc f).trans ?_
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hs c.coe_nonneg
  have hu := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl (piInverse f) y
  rw [norm_iteratedFDeriv_zero] at hu
  rw [le_div_iff₀' (by positivity), mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left hc' (by positivity))

/-- A fixed finite order of symbol estimates implies the uniform taper
bound for all scales and frequency indices. -/
theorem inverse_pieces (V : Type) [Fintype V] (A : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (g : ℕ → 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ j, ∀ k ≤ d, ∀ n ≤ d, SchwartzMap.seminorm ℝ k n (g j) ≤ B * ((1:ℝ)/2)^j) →
      ∀ T : ℝ, 0 < T →
      let b := rescaledCoeff T (fun j => ⇑(piInverse (g j)))
      (∀ j, Measurable (b j)) ∧
        ∀ j y, ‖b j y‖ ≤ C * B * ((1:ℝ)/2)^j * taper A (partScale j T) y := by
  obtain ⟨d,C,hC,h⟩ := piInverse_finite_order V (2 * A + Fintype.card V)
  refine ⟨d, taperConstant V A C, taperConstant_nonneg V A hC, ?_⟩
  intro g B hB hg T hT
  let f (j : ℕ) : (V → ℝ) → ℂ := piInverse (g j)
  have hm (j : ℕ) : Measurable (f j) := (piInverse (g j)).continuous.measurable
  refine ⟨measurable_rescaledCoeff T hm, ?_⟩
  have he : taperConstant V A C * B = taperConstant V A (C * B) := by
    unfold taperConstant
    ring
  rw [he]
  refine rescaledCoeff_bound (f := f) hT ?_
  intro j y
  rw [mul_assoc C B]
  exact h _ _ (by positivity) (hg j) y

end Entangled.Transfer
