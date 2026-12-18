module

public import Entangled.MixedPolar
public import Entangled.MixedResolvent
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Resolvents for differentiating the trace logarithm

The eigenbasis is used separately at each point to evaluate spectral
functions. The resolvent identity below compares any two points in the
original coordinates. No continuity of eigenvectors is needed.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset MeasureTheory Set Filter
open scoped Topology

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Inverse of tI + FFᵀ for positive t. -/
def logResolvent (F : Matrix I J ℝ) (t : ℝ) : Matrix I I ℝ :=
  (rotate F)ᵀ * diagonal (fun k => (t + spectrumOf F k)⁻¹) * rotate F

theorem logResolvent_entry (F : Matrix I J ℝ) (t : ℝ) (i j : I) :
    logResolvent F t i j = ∑ k, rotate F k i * (t + spectrumOf F k)⁻¹ * rotate F k j := by
  rw [logResolvent, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

theorem logResolvent_left (F : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) :
    logResolvent F t * (t • (1 : Matrix I I ℝ) + F * Fᵀ) = 1 := by
  have he : rotate F * (t • (1 : Matrix I I ℝ) + F * Fᵀ) =
      diagonal (fun i => t + spectrumOf F i) * rotate F := by
    have hu : diagonal (fun i => t + spectrumOf F i) =
        t • (1 : Matrix I I ℝ) + diagonal (spectrumOf F) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [hu, ← diag_gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc _ (rotate F)ᵀ,
      rotate_left, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  rw [logResolvent, Matrix.mul_assoc, he, ← Matrix.mul_assoc _ (diagonal _) (rotate F),
    Matrix.mul_assoc (rotate F)ᵀ (diagonal _) (diagonal _), diagonal_mul_diagonal]
  have hi (i : I) : (t + spectrumOf F i)⁻¹ * (t + spectrumOf F i) = 1 :=
    inv_mul_cancel₀ (add_pos_of_pos_of_nonneg ht (spectrum_nonneg F i)).ne'
  simp only [hi, diagonal_one, Matrix.mul_one, rotate_left]

theorem logResolvent_right (F : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) :
    (t • (1 : Matrix I I ℝ) + F * Fᵀ) * logResolvent F t = 1 :=
  mul_eq_one_comm.mp (logResolvent_left F ht)

theorem logResolvent_sub (F G : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) :
    logResolvent F t - logResolvent G t =
      logResolvent F t * (G * Gᵀ - F * Fᵀ) * logResolvent G t := by
  let T := t • (1 : Matrix I I ℝ)
  rw [← add_sub_add_left_eq_sub (G * Gᵀ) (F * Fᵀ) T, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc, logResolvent_right G ht, logResolvent_left F ht,
      Matrix.mul_one, Matrix.one_mul]

theorem logResolvent_abs (F : Matrix I J ℝ) {t : ℝ} (ht : 0 < t) (i j : I) :
    |logResolvent F t i j| ≤ (Fintype.card I : ℝ) * t⁻¹ := by
  have hr (k l : I) : |rotate F k l| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    have he : (∑ e, rotate F e l ^ 2) = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_true, sq] using
        congrArg (fun A : Matrix I I ℝ => A l l) (rotate_left F)
    rw [← he]
    exact single_le_sum (f := fun e => rotate F e l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)
  rw [logResolvent_entry]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, t⁻¹ := by
      refine sum_le_sum fun k _ => ?_
      have hs := spectrum_nonneg F k
      rw [abs_mul, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < t + spectrumOf F k)]
      apply (mul_le_of_le_one_right (by positivity) (hr k j)).trans
      apply (mul_le_of_le_one_left (by positivity) (hr k i)).trans
      simpa only [one_div] using one_div_le_one_div_of_le ht (le_add_of_nonneg_right hs)
    _ = _ := by simp

/-- Total absolute mass of a finite array. -/
def entryMass (D : Matrix I I ℝ) : ℝ := ∑ k, ∑ l, |D k l|

omit [DecidableEq I] in
theorem entryMass_nonneg (D : Matrix I I ℝ) : 0 ≤ entryMass D := by
  unfold entryMass
  positivity

theorem logResolvent_bound (F G : Matrix I J ℝ) (D : Matrix I I ℝ)
    {t : ℝ} (ht : 0 < t) (i j : I) :
    |(logResolvent F t * D * logResolvent G t) i j| ≤
      ((Fintype.card I : ℝ) * t⁻¹)^2 * entryMass D := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, entryMass, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, mul_right_comm, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (logResolvent_abs F ht i k) (logResolvent_abs G ht l j)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)

theorem logResolvent_integrable {δ : ℝ} (hd : 0 < δ)
    (F G : Matrix I J ℝ) (D : Matrix I I ℝ) (i j : I) :
    IntegrableOn (fun t => (logResolvent F t * D * logResolvent G t) i j) (Ioi δ) := by
  have hu : 0 ≤ (Fintype.card I : ℝ)^2 * entryMass D :=
    mul_nonneg (sq_nonneg _) (entryMass_nonneg D)
  refine (integrable_entry hd le_rfl le_rfl hu).mono' ?_ ?_
  · simp only [logResolvent_entry, Matrix.mul_apply]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    refine (logResolvent_bound F G D (hd.trans ht) i j).trans_eq ?_
    simp only [integrand, add_zero, div_eq_mul_inv, mul_inv]
    ring

private def logDiff (F : Matrix I J ℝ) (i j : I) (t : ℝ) :=
  ∑ k, (rotate F k i * rotate F k j) * integrand (spectrumOf F k) 0 (spectrumOf F k) t

private theorem logDiff_integrable {δ : ℝ} (hd : 0 < δ)
    (F : Matrix I J ℝ) (i j : I) : IntegrableOn (logDiff F i j) (Ioi δ) :=
  integrable_finsetSum _ fun k _ =>
    (integrable_entry hd (spectrum_nonneg F k) le_rfl (spectrum_nonneg F k)).const_mul _

private theorem logDiff_integral {δ : ℝ} (hd : 0 < δ)
    (F : Matrix I J ℝ) (i j : I) :
    (∫ t in Ioi δ, logDiff F i j t) = logMatrix δ F i j := by
  unfold logDiff
  rw [integral_finsetSum _ (fun k _ =>
      (integrable_entry hd (spectrum_nonneg F k) le_rfl (spectrum_nonneg F k)).const_mul _),
    logMatrix_entry]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, log_integral hd (spectrum_nonneg F k), spectralLog]
  ring

private theorem logDiff_eq (F : Matrix I J ℝ) (i j : I) {t : ℝ} (ht : 0 < t) :
    logDiff F i j t = (1 : Matrix I I ℝ) i j * t⁻¹ - logResolvent F t i j := by
  rw [← rotate_left F, Matrix.mul_apply, Finset.sum_mul, logResolvent_entry,
    ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hs := spectrum_nonneg F k
  rw [transpose_apply, integrand, add_zero]
  field_simp
  ring

/-- Exact increment of the logarithm in fixed coordinates. -/
theorem logMatrix_sub {δ : ℝ} (hd : 0 < δ) (F G : Matrix I J ℝ) (i j : I) :
    logMatrix δ G i j - logMatrix δ F i j =
      ∫ t in Ioi δ, (logResolvent F t * (G * Gᵀ - F * Fᵀ) * logResolvent G t) i j := by
  rw [← logDiff_integral hd G, ← logDiff_integral hd F,
    ← integral_sub (logDiff_integrable hd G i j) (logDiff_integrable hd F i j)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := hd.trans ht
  dsimp only
  rw [logDiff_eq G i j ht', logDiff_eq F i j ht', ← logResolvent_sub F G ht',
    Matrix.sub_apply]
  ring

end Entangled.Spectral
