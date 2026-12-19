module

public import Entangled.MoveTraceFrechet
public import Entangled.MoveLog
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Quadratic control on a fixed matrix ball

The second derivative is bounded by compactness. Integration of the
first two derivatives along the segment from zero retains two factors
of the matrix norm in the potential and one in its first derivative.
These constants are used only for integrability in §6.2.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Metric

theorem quadratic_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (f : X → ℝ) (hf : ContDiff ℝ 2 f)
    (hz : f 0 = 0) (hd : fderiv ℝ f 0 = 0) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X, ‖x‖ ≤ C →
      |f x| ≤ B * ‖x‖^2 ∧
      (∀ u, |fderiv ℝ f x u| ≤ B * ‖x‖ * ‖u‖) ∧
      (∀ u v, |fderiv ℝ (fderiv ℝ f) x u v| ≤ B * ‖u‖ * ‖v‖) := by
  let S := closedBall (0 : X) (max C 0)
  have hc : IsCompact S := isCompact_closedBall _ _
  have hs : Convex ℝ S := convex_closedBall _ _
  have h₀ : (0 : X) ∈ S := mem_closedBall_self (le_max_right _ _)
  have h₁ := hf.fderiv_right (m := 1) (by norm_num)
  have h₂ := (h₁.fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn h₂.continuousOn
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB _ h₀)
  have hu (x : X) (hx : x ∈ S) : ‖fderiv ℝ f x‖ ≤ B * ‖x‖ := by
    simpa only [hd, sub_zero] using hs.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => h₁.differentiable (by norm_num) y) hB h₀ hx
  refine ⟨B,hb,fun x hx => ?_⟩
  have hm : x ∈ S := mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.trans (le_max_left _ _))
  refine ⟨?_,fun u => ?_,fun u v => ?_⟩
  · have hy (y : X) (hy : y ∈ closedBall 0 ‖x‖) : ‖fderiv ℝ f y‖ ≤ B * ‖x‖ := by
      have hy' := mem_closedBall.mp hy
      rw [dist_zero_right] at hy'
      exact (hu y (closedBall_subset_closedBall (hx.trans (le_max_left _ _)) hy)).trans
        (mul_le_mul_of_nonneg_left hy' hb)
    have h := (convex_closedBall (0 : X) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by norm_num) y) hy
      (mem_closedBall_self (norm_nonneg _)) (show x ∈ closedBall 0 ‖x‖ by simp)
    simpa only [hz, sub_zero, Real.norm_eq_abs, sq, mul_assoc] using h
  · rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hu x hm) (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    let H := fderiv ℝ (fderiv ℝ f) x
    exact ((H u).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      ((H.le_opNorm u).trans (mul_le_mul_of_nonneg_right (hB x hm) (norm_nonneg _)))
      (norm_nonneg _))

open scoped Matrix.Norms.Elementwise

theorem potential_compact (I J : Type) [Fintype I] [DecidableEq I] [Fintype J]
    {δ : ℝ} (hd : 0 < δ) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ F : Matrix I J ℝ, ‖F‖ ≤ C →
      |potential δ F| ≤ B * ‖F‖^2 ∧
      (∀ U, |fderiv ℝ (potential δ) F U| ≤ B * ‖F‖ * ‖U‖) ∧
      (∀ U V, |fderiv ℝ (fderiv ℝ (potential δ)) F U V| ≤ B * ‖U‖ * ‖V‖) := by
  have hs : ContDiff ℝ 2 (potential δ : Matrix I J ℝ → ℝ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    refine potential_contDiffAt (F := id) hd ?_
    have he (i j) : ContDiffAt ℝ 2 (fun F : Matrix I J ℝ => F i j) x :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt
    intro i j
    simp only [id_eq, Matrix.mul_apply, transpose_apply]
    exact ContDiffAt.sum fun k _ => (he i k).mul (he j k)
  have hz : potential δ (0 : Matrix I J ℝ) = 0 := by
    obtain ⟨hl,hu⟩ := potential_bounds hd (0 : Matrix I J ℝ)
    exact le_antisymm (by simpa [energy] using hu) hl
  have hm : IsLocalMin (potential δ : Matrix I J ℝ → ℝ) 0 :=
    Filter.Eventually.of_forall fun x => hz.trans_le (potential_bounds hd x).1
  exact quadratic_compact _ hs hz hm.fderiv_eq_zero C

end Entangled.Spectral
