module

public import Entangled.ExponentialSchwartz
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-!
# Extension of the odd exponential estimate to arbitrary complex L² inputs

Both the local wavelet and its spatially shifted version are interpreted
by genuine integrals. The density argument parallels `SquareLp.lean`.
-/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real Module Filter
open scoped SchwartzMap ENNReal Topology

private abbrev L := Lp ℂ 2 (volume : Measure ℝ)

/-- Pulling an input back by a nondegenerate affine map preserves membership in L². -/
theorem memLp_affine (f : ℝ → ℂ) (hf : MemLp f 2 volume) {t : ℝ} (ht : t ≠ 0) (z : ℝ) :
    MemLp (fun s => f (z + t * s)) 2 volume := by
  have hm : MemLp f 2 (Measure.map (fun v : ℝ => z + t • v) volume) := by
    change MemLp f 2 (Measure.map ((fun x : ℝ => z + x) ∘ (fun v : ℝ => t • v)) volume)
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume ht,
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (by fun_prop)

theorem wave_integrable (f : ℝ → ℂ) (hf : MemLp f 2 volume) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    Integrable (fun s => f (z + t * s) * (W s : ℂ)) volume :=
  (memLp_affine f hf ht.ne' z).integrable_mul memLp_W

private def test (t z x : ℝ) : ℂ := K (t⁻¹ * (x - z))

private theorem test_memLp {t : ℝ} (ht : 0 < t) (z : ℝ) :
    MemLp (test t z) 2 volume := by
  have he : test t z = fun x => K (-(t⁻¹ * z) + t⁻¹ * x) := by
    funext x
    unfold test
    congr 1
    ring
  rw [he]
  exact memLp_affine K memLp_W (inv_ne_zero ht.ne') _

private def linearWave {t : ℝ} (ht : 0 < t) (z : ℝ) : L →L[ℂ] ℂ :=
  t⁻¹ • ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip
    ((test_memLp ht z).toLp (test t z))

private theorem linearWave_eval (f : ℝ → ℂ) (hf : MemLp f 2 volume)
    {t : ℝ} (ht : 0 < t) (z : ℝ) :
    linearWave ht z (hf.toLp f) = wave f t z := by
  let k := fun x => f x * test t z x
  have he : wave f t z = t⁻¹ • ∫ x, k x := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun x => k (z + x)) t (hR := ht.le)
    rw [integral_add_left_eq_self k z, finrank_self, pow_one] at h
    rw [← h]
    unfold wave
    simp only [k, test, K, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']
  rw [he, linearWave, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, (test_memLp ht z).coeFn_toLp] with x hx hx'
  rw [ContinuousLinearMap.mul_apply', hx, hx']

set_option maxHeartbeats 600000 in
private theorem approximation (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    ∃ a : ℕ → 𝓢(ℝ, ℂ),
      Tendsto (fun n => eLpNorm (⇑(a n)) 2 volume) atTop (𝓝 (eLpNorm f 2 volume)) ∧
      ∀ t : ℝ, 0 < t → ∀ z, Tendsto (fun n => wave (a n) t z) atTop (𝓝 (wave f t z)) := by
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
    have hw := ((linearWave ht z).continuous.tendsto (hf.toLp f)).comp h
    have hn (n : ℕ) : linearWave ht z ((a n).toLp 2 volume) = wave (a n) t z :=
      linearWave_eval _ ((a n).memLp 2 volume) ht z
    simpa only [Function.comp_def, hn, linearWave_eval _ hf ht z] using hw

private def energy (f : ℝ → ℂ) (u : ℝ × ℝ) : ℝ≥0∞ :=
  ‖wave f u.1 u.2‖ₑ ^ 2 * ENNReal.ofReal u.1⁻¹

private theorem energy_measurable (f : 𝓢(ℝ, ℂ)) : Measurable (energy f) := by
  have h : StronglyMeasurable (fun u : (ℝ × ℝ) × ℝ =>
      f (u.1.2 + u.1.1 * u.2) * (W u.2 : ℂ)) := by
    apply Measurable.stronglyMeasurable
    have hm := f.continuous.measurable
    fun_prop
  exact ((h.integral_prod_right' (ν := volume)).measurable.enorm.pow_const (2 : ℕ)).mul
    (measurable_fst.inv.ennreal_ofReal)

private theorem inner_energy (f : ℝ → ℂ) (t : ℝ) :
    (∫⁻ z, energy f (t,z)) = (∫⁻ z, ‖wave f t z‖ₑ ^ 2) * ENNReal.ofReal t⁻¹ :=
  lintegral_mul_const' (ENNReal.ofReal t⁻¹) (fun z => ‖wave f t z‖ₑ ^ 2) ENNReal.ofReal_ne_top

/-- All scales and centers. The kernel is `W(s) = sgn(s) exp(-|s|)/2`
away from zero. The bound includes all square-integrable representatives. -/
theorem square_bound (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    (∫⁻ t in Ioi (0 : ℝ), (∫⁻ z : ℝ, ‖∫ s : ℝ, f (z + t * s) * (W s : ℂ)‖ₑ ^ 2) *
      ENNReal.ofReal t⁻¹) ≤ eLpNorm f 2 volume ^ 2 := by
  obtain ⟨a, ha, hfa⟩ := approximation f hf
  let F (n : ℕ) := energy (a n)
  have hm (n : ℕ) : Measurable (F n) := energy_measurable _
  have ht (t : ℝ) (ht : 0 < t) (z : ℝ) :
      Tendsto (fun n => F n (t,z)) atTop (𝓝 (energy f (t,z))) := by
    have hw := (hfa t ht z).enorm
    have h := ENNReal.Tendsto.mul hw (.inr enorm_ne_top) hw (.inr enorm_ne_top)
    unfold F energy
    simp only [sq]
    exact (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h
  let ν := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
  have he (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ u, g u ∂ν) = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, g (t,z) :=
    lintegral_prod _ hg.aemeasurable
  have h := lintegral_liminf_le (μ := ν) (u := atTop) hm
  rw [he _ (Measurable.liminf hm)] at h
  simp_rw [fun n => he (F n) (hm n)] at h
  have hlim : Tendsto (fun n => eLpNorm (⇑(a n)) 2 volume ^ 2) atTop
      (𝓝 (eLpNorm f 2 volume ^ 2)) := by
    simp only [sq]
    exact ENNReal.Tendsto.mul ha (.inr hf.ne) ha (.inr hf.ne)
  refine le_trans (le_of_eq ?_) (h.trans ((liminf_le_liminf ?_).trans_eq hlim.liminf_eq))
  · refine setLIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht'
    change (∫⁻ z, ‖wave f t z‖ₑ ^ 2) * ENNReal.ofReal t⁻¹ = _
    rw [← inner_energy]
    refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
    exact (ht t ht' z).liminf_eq.symm
  · apply Eventually.of_forall
    intro n
    dsimp only [F]
    simp_rw [inner_energy]
    exact square_schwartz (a n)

end Entangled.Exponential
