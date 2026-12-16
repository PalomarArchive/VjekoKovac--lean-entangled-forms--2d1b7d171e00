module

public import Entangled.LeafEnergyDef
public import Entangled.ExponentialLeaf

@[expose] public section

/-!
# Integrating the size of one or two selected leaves

The averaging in the leaf shift costs a factor of at most two on the
square-function norm, uniformly in the initial shift. This gives a
product bound with a constant depending only on the two edge Jacobians.
-/

noncomputable section
namespace Entangled.Exponential

open MeasureTheory Set Real
open scoped ENNReal

private abbrev U := ℝ × Plane

private abbrev measureU : Measure U :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

private abbrev ρ : Measure ℝ := volume.restrict (Ioc 0 1)

private def w (u : U) : ℝ≥0∞ := ENNReal.ofReal u.1⁻¹

private theorem w_measurable : Measurable w := measurable_fst.inv.ennreal_ofReal

private theorem average_square {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂ρ) ^ 2 ≤ ∫⁻ r, f r ^ 2 ∂ρ := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two
    hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_one,
    ρ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    ENNReal.one_rpow] at hh
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
  rw [← ENNReal.rpow_mul_natCast, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    ENNReal.rpow_one]

private theorem mean_energy (b : U → ℝ → ℝ≥0∞)
    (hb : Measurable (Function.uncurry b)) (M : ℝ≥0∞)
    (hb' : ∀ r, (∫⁻ u, b u r ^ 2 * w u ∂measureU) ≤ M) :
    (∫⁻ u, (∫⁻ r, b u r ∂ρ) ^ 2 * w u ∂measureU) ≤ M := by
  have hm : Measurable (Function.uncurry (fun u r => b u r ^ 2 * w u)) :=
    (hb.pow_const (2 : ℕ)).fun_mul (w_measurable.comp measurable_fst)
  calc
    _ ≤ ∫⁻ u, ∫⁻ r, b u r ^ 2 * w u ∂ρ ∂measureU := by
      refine lintegral_mono fun u => ?_
      rw [lintegral_mul_const' (w u) _ ENNReal.ofReal_ne_top]
      have h : Measurable (b u) := hb.comp (measurable_const.prodMk measurable_id)
      exact mul_le_mul_left (average_square h) _
    _ = ∫⁻ r, ∫⁻ u, b u r ^ 2 * w u ∂measureU ∂ρ := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, M ∂ρ := lintegral_mono hb'
    _ = M := by simp [ρ, Real.volume_Ioc]

private theorem size_energy (a b : U → ℝ≥0∞) (ha : Measurable a) (M : ℝ≥0∞)
    (ha' : (∫⁻ u, a u ^ 2 * w u ∂measureU) ≤ M)
    (hb' : (∫⁻ u, b u ^ 2 * w u ∂measureU) ≤ M) :
    (∫⁻ u, (a u + b u) ^ 2 * w u ∂measureU) ≤ 4 * M := by
  calc
    _ ≤ ∫⁻ u, 2 * (a u ^ 2 * w u + b u ^ 2 * w u) ∂measureU := by
      refine lintegral_mono fun u => ?_
      have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (a u) (b u) (by norm_num : (1 : ℝ) ≤ 2)
      rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two] at h
      rw [← add_mul, ← mul_assoc]
      exact mul_le_mul_left h _
    _ ≤ 2 * (M + M) := by
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_left ((ha.pow_const (2 : ℕ)).fun_mul w_measurable)]
      exact mul_le_mul_right (add_le_add ha' hb') _
    _ = _ := by ring

variable {V E : Type} [Fintype E]

theorem leafWave_energy (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e : E) (g : Plane → ℂ) (hm : Measurable g) (hg : MemLp g 2 volume) (v : V → ℝ) :
    (∫⁻ u, ‖leafWave G L e g v u‖ₑ ^ 2 * ENNReal.ofReal u.1⁻¹
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) ≤
      jac G L e * eLpNorm g 2 volume ^ 2 := by
  have ha : Measurable (leafWave G L e g v) :=
    (leafWave_measurable G L e g hm).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod (fun u => ‖leafWave G L e g v u‖ₑ ^ 2 * ENNReal.ofReal u.1⁻¹) ((ha.enorm.pow_const (2 : ℕ)).fun_mul w_measurable).aemeasurable]
  refine le_trans (le_of_eq ?_) (leaf_square G L ht e g hm hg v)
  refine lintegral_congr_ae (ae_of_all _ fun t => ?_)
  exact lintegral_mul_const' (ENNReal.ofReal t⁻¹)
    (fun z => ‖leafWave G L e g v (t,z)‖ₑ ^ 2) ENNReal.ofReal_ne_top

variable [DecidableEq V]

theorem leafSize_energy (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e : E) (g : Plane → ℂ) (hm : Measurable g) (hg : MemLp g 2 volume) (v : V → ℝ) :
    (∫⁻ u, leafSize G L e g v u ^ 2 * ENNReal.ofReal u.1⁻¹
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) ≤
      4 * jac G L e * eLpNorm g 2 volume ^ 2 := by
  let a := fun u => ‖leafWave G L e g v u‖ₑ
  let b := fun u r => ‖leafWave G L e g (leafShift G e v r) u‖ₑ
  have ha : Measurable a :=
    (leafWave_measurable G L e g hm).enorm.comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (Function.uncurry b) :=
    (leafWave_measurable G L e g hm).enorm.comp
      (((leafShift_measurable G e).comp
        (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)
  rw [mul_assoc]
  exact size_energy a (fun u => ∫⁻ r, b u r ∂ρ) ha _
    (leafWave_energy G L ht e g hm hg v)
    (mean_energy b hb _ fun r => leafWave_energy G L ht e g hm hg (leafShift G e v r))

private theorem pair_root (a b c : ℝ≥0∞) :
    (a ^ 2 * c) ^ (1 / 2 : ℝ) * (b ^ 2 * c) ^ (1 / 2 : ℝ) = a * b * c := by
  have hx (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
    rw [← ENNReal.rpow_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one]
  have hn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ hn, ENNReal.mul_rpow_of_nonneg _ _ hn, hx, hx,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hn hn,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.rpow_one]

private theorem energy_root (x y : ℝ≥0∞) (hx : x ≠ ∞) :
    (4 * x * y ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (2 * √x.toReal) * y := by
  have hw : (4 : ℝ≥0∞) * x = ENNReal.ofReal (2 * √x.toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hx]
    norm_num
  rw [hw, ← mul_pow, ← ENNReal.rpow_natCast_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]

set_option maxHeartbeats 600000 in
/-- Joint estimate for any two edges, including edges with a common second
endpoint. All dependence on the linear forms is explicit. -/
theorem leafSize_pair (G : Graph V E) (L : Forms V) (ht : Transverse G L)
    (e f : E) (g h : Plane → ℂ) (hm : Measurable g) (hn : Measurable h)
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) (v : V → ℝ) :
    (∫⁻ u, leafSize G L e g v u * leafSize G L f h v u * ENNReal.ofReal u.1⁻¹
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) ≤
      ENNReal.ofReal (4 * √(jac G L e).toReal * √(jac G L f).toReal) *
        (eLpNorm g 2 volume * eLpNorm h 2 volume) := by
  have ha : Measurable (leafSize G L e g v) :=
    (leafSize_measurable G L e g hm).comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (leafSize G L f h v) :=
    (leafSize_measurable G L f h hn).comp (measurable_const.prodMk measurable_id)
  have hr : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcs := ENNReal.lintegral_mul_norm_pow_le (μ := measureU)
    (((ha.pow_const (2 : ℕ)).fun_mul w_measurable).aemeasurable)
    (((hb.pow_const (2 : ℕ)).fun_mul w_measurable).aemeasurable) hr hr (by norm_num)
  simp_rw [pair_root] at hcs
  refine hcs.trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow (leafSize_energy G L ht e g hm hg v) hr)
    (ENNReal.rpow_le_rpow (leafSize_energy G L ht f h hn hh v) hr)).trans_eq ?_)
  rw [energy_root (jac G L e) _ ENNReal.ofReal_ne_top, energy_root (jac G L f) _ ENNReal.ofReal_ne_top,
    mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

end Entangled.Exponential
