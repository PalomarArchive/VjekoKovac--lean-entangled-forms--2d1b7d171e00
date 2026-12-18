module

public import Entangled.ShiftCone
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Integrated variation of nontangential weights in §6.1

The sum of absolute derivatives in scale and centre is at most twice
the absolute scale derivative. Integrating in scale first thus costs
at most twice the initial excess over the cutoff. The bound is uniform
in the truncation and requires only a uniform excess estimate to pass
to the entire positive half-line.
-/

@[expose] public noncomputable section
namespace Entangled.Cone
open MeasureTheory Set
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Sum of magnitudes of all entries of the gradient, in the coordinates
of the manuscript. At a nondifferentiability point the total Fréchet
derivative has value zero by convention. -/
def gradientSize (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) : ℝ :=
  let A := fderiv ℝ (fun z : ℝ × (ι → ℝ) => envelope f z.1 z.2) (t,p)
  |A (1,0)| + ∑ i, |A (0, Pi.single i 1)|

theorem gradientSize_nonneg (f : ℝ × (ι → ℝ) → ℝ) (t : ℝ) (p : ι → ℝ) :
    0 ≤ gradientSize f t p := by
  unfold gradientSize
  dsimp only
  exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem measurable_gradientSize (f : ℝ × (ι → ℝ) → ℝ) :
    Measurable (Function.uncurry (gradientSize f)) := by
  unfold Function.uncurry gradientSize
  dsimp only
  let v (z : ℝ × (ι → ℝ)) := envelope f z.1 z.2
  simp_rw [← Real.norm_eq_abs]
  exact (measurable_fderiv_apply_const ℝ v (1,0)).norm.add
    (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_fderiv_apply_const ℝ v (0, Pi.single i 1)).norm)

namespace Control

variable {d : ℕ} {τ B : ℝ} {f : ℝ × (ι → ℝ) → ℝ}

theorem gradientSize_bound (hf : Control f d τ B) {t : ℝ} (ht : 0 < t) (p : ι → ℝ) :
    gradientSize f t p ≤ 2 * |deriv (fun s => envelope f s p) t| ∧
    gradientSize f t p ≤ 2 * ((d:ℝ) * envelope f t p / t) := by
  let v (z : ℝ × (ι → ℝ)) := envelope f z.1 z.2
  let A := fderiv ℝ v (t,p)
  change |A (1,0)| + ∑ i, |A (0, Pi.single i 1)| ≤ _ ∧
    |A (1,0)| + ∑ i, |A (0, Pi.single i 1)| ≤ _
  by_cases h : DifferentiableAt ℝ v (t,p)
  · obtain ⟨hl,hupper⟩ := hf.differential ht p A h.hasFDerivAt
    have hs : HasDerivAt (fun s : ℝ => (s,p)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const _ _)
    have hd : HasFDerivAt v A ((fun s : ℝ => (s,p)) t) := h.hasFDerivAt
    have hu := hd.comp_hasDerivAt t hs
    have he : deriv (fun s => envelope f s p) t = A (1,0) :=
      hu.deriv
    have hneg : A (1,0) ≤ 0 := neg_nonneg.mp
      ((Finset.sum_nonneg (fun _ _ => abs_nonneg _)).trans hl)
    rw [he, abs_of_nonpos hneg]
    constructor <;> linarith
  · have hA : A = 0 := fderiv_zero_of_not_differentiableAt h
    have hx := hf.cutoff.trans (hf.bounds ht p).1
    rw [hA]
    simp only [zero_apply, abs_zero, Finset.sum_const_zero, add_zero]
    constructor <;> positivity

/-- Pointwise in the centre coordinates. -/
theorem gradientSize_interval (hf : Control f d τ B) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (p : ι → ℝ) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (gradientSize f t p)) ≤
      ENNReal.ofReal (2 * (envelope f a p - τ)) := by
  obtain ⟨hi,hv⟩ := hf.variation ha hab p
  rw [intervalIntegral.integral_of_le hab] at hv
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv
    (by norm_num : (0:ℝ) ≤ 2)))
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hj.const_mul _)
    (ae_of_all _ fun _ => by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact ENNReal.ofReal_le_ofReal (hf.gradientSize_bound (ha.trans ht.1) p).1

theorem gradientSize_window (hf : Control f d τ B) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ∫⁻ p, ENNReal.ofReal (gradientSize f t p)) ≤
      2 * (∫⁻ p, ENNReal.ofReal (envelope f a p - τ)) := by
  rw [lintegral_lintegral_swap (measurable_gradientSize f |>.ennreal_ofReal |>.aemeasurable),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  apply lintegral_mono
  intro p
  exact (hf.gradientSize_interval ha hab p).trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat])

/-- A uniform budget at each single scale gives a bound for the integrated
gradient on the whole scale-centre space. -/
theorem gradientSize_global (hf : Control f d τ B) {R : ℝ≥0∞}
    (hR : ∀ a : ℝ, 0 < a → (∫⁻ p, ENNReal.ofReal (envelope f a p - τ)) ≤ R) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ p, ENNReal.ofReal (gradientSize f t p)) ≤ 2 * R := by
  let s (n : ℕ) := Ioc ((n:ℝ)+1)⁻¹ ((n:ℝ)+1)
  have hm : Monotone s := fun i j hij =>
    Ioc_subset_Ioc (inv_anti₀ (by positivity) (by gcongr)) (by gcongr)
  have hs : Ioi (0:ℝ) = ⋃ n, s n := by
    ext x
    simp only [s, mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (max x⁻¹ x)
      rw [max_lt_iff] at hn
      exact ⟨n, (inv_lt_comm₀ (by positivity) hx).mpr (by linarith), by linarith⟩
    · rintro ⟨n,hn,_⟩
      exact lt_trans (by positivity) hn
  rw [hs, setLIntegral_iUnion_of_directed _ hm.directed_le]
  refine iSup_le fun n => (hf.gradientSize_window (a := ((n:ℝ)+1)⁻¹)
    (b := (n:ℝ)+1) (by positivity) ?_).trans (mul_le_mul_right (hR _ (by positivity)) _)
  exact (inv_le_one_of_one_le₀ (by simp)).trans (by simp)

end Control
end Entangled.Cone
