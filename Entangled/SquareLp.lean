module

public import Mathlib.MeasureTheory.Group.Integral
public import Entangled.Square
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-!
# Extension from Schwartz inputs to all square-integrable inputs

At every fixed center and positive scale the local wavelet integral is
a continuous linear functional on the input space. We use mathlib's density
of Schwartz maps in `L²`, followed by Fatou's lemma on the whole half-space.
The two kernels remain fixed and have mean zero separately.
-/

noncomputable section
namespace Entangled.Square

open MeasureTheory Set Real Module Filter
open scoped SchwartzMap ENNReal Topology

private abbrev P := ℝ × ℝ
local instance planeHaar : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

private abbrev L := Lp ℂ 2 (volume : Measure P)

private def wave (f : P → ℂ) (ψ : 𝓢(P, ℂ)) (t : ℝ) (z : P) : ℂ :=
  ∫ v, f (z + t • v) * ψ v

private def test (ψ : 𝓢(P, ℂ)) {t : ℝ} (ht : 0 < t) (z : P) : 𝓢(P, ℂ) :=
  SchwartzMap.compSubConstCLM ℝ z
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      ((inverseDil P ht).trans (ContinuousLinearEquiv.neg ℝ)) ψ)

private theorem test_apply (ψ : 𝓢(P, ℂ)) {t : ℝ} (ht : 0 < t) (z x : P) :
    test ψ ht z x = ψ (t⁻¹ • (x - z)) := by
  change ψ (-((-t)⁻¹ • (x - z))) = _
  rw [inv_neg, neg_smul, neg_neg]

private def linearWave (ψ : 𝓢(P, ℂ)) {t : ℝ} (ht : 0 < t) (z : P) : L →L[ℂ] ℂ :=
  (t ^ finrank ℝ P)⁻¹ • ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip
    ((test ψ ht z).toLp 2 volume)

/-- The change of variables to the physical edge plane, as a bounded linear pairing. -/
private theorem linearWave_eval (f : P → ℂ) (hf : MemLp f 2 volume) (ψ : 𝓢(P, ℂ))
    {t : ℝ} (ht : 0 < t) (z : P) :
    linearWave ψ ht z (hf.toLp f) = wave f ψ t z := by
  let k := fun x => f x * test ψ ht z x
  have he : wave f ψ t z = (t ^ finrank ℝ P)⁻¹ • ∫ x, k x := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun x => k (z + x)) t (hR := ht.le)
    rw [integral_add_left_eq_self k z] at h
    rw [← h]
    unfold wave
    simp only [k, test_apply, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  rw [he, linearWave, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, (test ψ ht z).coeFn_toLp 2 volume] with x hx hx'
  rw [ContinuousLinearMap.mul_apply', hx, hx']

set_option maxHeartbeats 600000 in
private theorem approximation (f : P → ℂ) (hf : MemLp f 2 volume) (ψ : 𝓢(P, ℂ)) :
    ∃ a : ℕ → 𝓢(P, ℂ),
      Tendsto (fun n => eLpNorm (⇑(a n)) 2 volume) atTop (𝓝 (eLpNorm f 2 volume)) ∧
      ∀ t : ℝ, 0 < t → ∀ z, Tendsto (fun n => wave (a n) ψ t z) atTop (𝓝 (wave f ψ t z)) := by
  obtain ⟨seq, hs, hlim⟩ := mem_closure_iff_seq_limit.mp
    (SchwartzMap.denseRange_toLpCLM (p := 2) (by norm_num) (hf.toLp f))
  choose a ha using hs
  have h : Tendsto (fun n => (a n).toLp 2 volume) atTop (𝓝 (hf.toLp f)) := by
    have he : (fun n => (a n).toLp 2 volume) = seq := by
      funext n
      simpa only [SchwartzMap.toLpCLM_apply] using ha n
    rw [he]
    exact hlim
  refine ⟨a, ?_, ?_⟩
  · have hh := h.enorm
    have hn (n : ℕ) : ‖(a n).toLp 2 volume‖ₑ = eLpNorm (⇑(a n)) 2 volume :=
      (Lp.enorm_def _).trans (eLpNorm_congr_ae ((a n).coeFn_toLp 2 volume))
    simpa only [hn, Lp.enorm_toLp] using hh
  · intro t ht z
    have hw := ((linearWave ψ ht z).continuous.tendsto (hf.toLp f)).comp h
    have hn (n : ℕ) : linearWave ψ ht z ((a n).toLp 2 volume) = wave (a n) ψ t z :=
      linearWave_eval _ ((a n).memLp 2) ψ ht z
    simpa only [Function.comp_def, hn, linearWave_eval _ hf ψ ht z] using hw

private abbrev HalfSpace := ℝ × P
private def Λ (f g : P → ℂ) (ψ χ : 𝓢(P, ℂ)) (u : HalfSpace) : ℝ≥0∞ :=
  ‖wave f ψ u.1 u.2‖ₑ * ‖wave g χ u.1 u.2‖ₑ * ENNReal.ofReal u.1⁻¹

private theorem measurable_Λ (f g ψ χ : 𝓢(P, ℂ)) : Measurable (Λ f g ψ χ) := by
  have hm (F K : 𝓢(P, ℂ)) : Measurable (fun u : HalfSpace => wave F K u.1 u.2) := by
    have hh : StronglyMeasurable (fun u : HalfSpace × P => F (u.1.2 + u.1.1 • u.2) * K u.2) :=
      ((F.continuous.comp (by fun_prop : Continuous
        (fun u : HalfSpace × P => u.1.2 + u.1.1 • u.2))).mul
          (K.continuous.comp continuous_snd)).stronglyMeasurable
    exact (hh.integral_prod_right' (ν := volume)).measurable
  exact ((hm f ψ).enorm.mul (hm g χ).enorm).mul (measurable_fst.inv.ennreal_ofReal)

/-- Fatou on the product measure. The pointwise limit is only needed on
positive scales, and the original inputs may be given by a.e. representatives. -/
private theorem weighted_fatou (F : ℕ → HalfSpace → ℝ≥0∞) (hm : ∀ n, Measurable (F n))
    (W : HalfSpace → ℝ≥0∞) (ht : ∀ t : ℝ, 0 < t → ∀ z,
      Tendsto (fun n => F n (t,z)) atTop (𝓝 (W (t,z)))) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, W (t,z)) ≤
      liminf (fun n => ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, F n (t,z)) atTop := by
  let ν := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure P)
  have he (f : HalfSpace → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ u, f u ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, f (t,z) :=
    lintegral_prod _ hf.aemeasurable
  have h := lintegral_liminf_le (μ := ν) (u := atTop) hm
  rw [he _ (Measurable.liminf hm)] at h
  simp_rw [fun n => he (F n) (hm n)] at h
  refine le_trans (le_of_eq ?_) h
  refine setLIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht'
  refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
  exact (ht t ht' z).liminf_eq.symm

private theorem weight_inside (f g : P → ℂ) (ψ χ : 𝓢(P, ℂ)) (t : ℝ) :
    (∫⁻ z, Λ f g ψ χ (t,z)) =
      (∫⁻ z, ‖wave f ψ t z‖ₑ * ‖wave g χ t z‖ₑ) * ENNReal.ofReal t⁻¹ :=
  lintegral_mul_const' (ENNReal.ofReal t⁻¹)
    (fun z => ‖wave f ψ t z‖ₑ * ‖wave g χ t z‖ₑ) ENNReal.ofReal_ne_top

/-- All scales and centers, with arbitrary complex `L²` inputs. -/
theorem pair_L2 (f g : (ℝ × ℝ) → ℂ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ψ χ : 𝓢(ℝ × ℝ, ℂ)) (hψ : (∫ x, ψ x) = 0) (hχ : (∫ x, χ x) = 0) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ × ℝ,
      ‖∫ v, f (z + t • v) * ψ v‖ₑ * ‖∫ v, g (z + t • v) * χ v‖ₑ) * ENNReal.ofReal t⁻¹) ≤
    ENNReal.ofReal (√(cost (euclidean ψ)) * √(cost (euclidean χ))) *
      (eLpNorm f 2 volume * eLpNorm g 2 volume) := by
  obtain ⟨a, ha, hfa⟩ := approximation f hf ψ
  obtain ⟨b, hb, hgb⟩ := approximation g hg χ
  have ht (t : ℝ) (ht : 0 < t) (z : P) :
      Tendsto (fun n => Λ (a n) (b n) ψ χ (t,z)) atTop (𝓝 (Λ f g ψ χ (t,z))) := by
    have h := ENNReal.Tendsto.mul (hfa t ht z).enorm (.inr enorm_ne_top)
      (hgb t ht z).enorm (.inr enorm_ne_top)
    exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h
  let C := ENNReal.ofReal (√(cost (euclidean ψ)) * √(cost (euclidean χ)))
  have he : Tendsto (fun n => C * (eLpNorm (⇑(a n)) 2 volume * eLpNorm (⇑(b n)) 2 volume))
      atTop (𝓝 (C * (eLpNorm f 2 volume * eLpNorm g 2 volume))) :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
      (ENNReal.Tendsto.mul ha (.inr hg.ne) hb (.inr hf.ne))
  have hs := weighted_fatou (fun n => Λ (a n) (b n) ψ χ)
    (fun n => measurable_Λ (a n) (b n) ψ χ) (Λ f g ψ χ) ht
  simp_rw [weight_inside] at hs
  refine hs.trans ((liminf_le_liminf ?_).trans_eq he.liminf_eq)
  exact Eventually.of_forall fun n => pair_bound (a n) (b n) ψ χ hψ hχ

end Entangled.Square
