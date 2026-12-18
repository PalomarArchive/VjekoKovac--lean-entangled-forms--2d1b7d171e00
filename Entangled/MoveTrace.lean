module

public import Entangled.MoveTraceD

/-!
# Differentiating Φ and the first variation in §4.3

The only path assumptions concern the entries of the Gram matrix and
the varying perturbation. Thus the statements include singular Gram
matrices and paths along which eigenvalues coalesce.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset Filter Asymptotics
open scoped Topology

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The derivative of the first measure variation. In the notation of
the paper, D is the weight change in G and W the weight change in V. -/
theorem logPair_hasDerivAt {δ s : ℝ} {F : ℝ → Matrix I J ℝ}
    {V : ℝ → Matrix I I ℝ} {D W : Matrix I I ℝ} (hd : 0 < δ)
    (hg : ∀ i j, HasDerivAt (fun t => (F t * (F t)ᵀ) i j) (D i j) s)
    (hv : ∀ i j, HasDerivAt (fun t => V t i j) (W i j) s) :
    HasDerivAt (fun t => logPair δ (F t) (V t))
      (polarization δ (F s) D (V s) + logPair δ (F s) W) s := by
  rw [← logDifferential_pair hd]
  simp only [logPair_sum, hsDot_sum, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (logMatrix_hasDerivAt hd hg i j).fun_mul (hv i j)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem fderiv_sandwich {f g h : X → ℝ} {x : X} {d : X →L[ℝ] ℝ}
    (hf : HasFDerivAt f d x) (hg : HasFDerivAt g d x)
    (h₁ : ∀ y, f y - f x ≤ h y - h x) (h₂ : ∀ y, h y - h x ≤ g y - g x) :
    HasFDerivAt h d x := by
  apply HasFDerivAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hf.isLittleO.def hε, hg.isLittleO.def hε] with y hy hy'
  rw [Real.norm_eq_abs, abs_le] at hy hy' ⊢
  exact ⟨hy.1.trans (sub_le_sub_right (h₁ y) _), (sub_le_sub_right (h₂ y) _).trans hy'.2⟩

/-- Differentiation of the trace potential by the two supporting planes
at the endpoints of every secant. -/
theorem potential_hasFDerivAt {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => (F y * (F y)ᵀ) i j) x) :
    HasFDerivAt (fun y => potential δ (F y))
      (∑ i, ∑ j, logMatrix δ (F x) i j • fderiv ℝ (fun y => (F y * (F y)ᵀ) i j) x) x := by
  let V (y : X) := F y * (F y)ᵀ - F x * (F x)ᵀ
  let d := ∑ i, ∑ j, logMatrix δ (F x) i j • fderiv ℝ (fun y => (F y * (F y)ᵀ) i j) x
  have hL : HasFDerivAt (fun y => logPair δ (F x) (V y)) d x := by
    simp only [d, V, logPair_sum, Matrix.sub_apply]
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      weighted_increment (a := fun _ => logMatrix δ (F x) i j) continuousAt_const (hg i j)
  have hR : HasFDerivAt (fun y => logPair δ (F y) (V y)) d x := by
    simp only [d, V, logPair_sum, Matrix.sub_apply]
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      weighted_increment (logMatrix_hasFDerivAt hd hg i j).continuousAt (hg i j)
  have hl : logPair δ (F x) (V x) = 0 := by simp [V, logPair_sum]
  refine fderiv_sandwich hL hR ?_ ?_
  · intro y
    have hu := klein hd (F x) (F y)
    unfold remainder at hu
    change 0 ≤ _ - logPair δ (F x) (V y) at hu
    rw [hl, sub_zero]
    exact sub_nonneg.mp hu
  · intro y
    have hu := klein hd (F y) (F x)
    have he : logPair δ (F y) (F x * (F x)ᵀ - F y * (F y)ᵀ) = -logPair δ (F y) (V y) := by
      rw [show F x * (F x)ᵀ - F y * (F y)ᵀ = -V y by unfold V; rw [neg_sub]]
      simp [logPair_sum, Finset.sum_neg_distrib]
    rw [remainder, he] at hu
    rw [hl, sub_zero]
    linarith

theorem potential_fderiv {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => (F y * (F y)ᵀ) i j) x) (v : X) :
    fderiv ℝ (fun y => potential δ (F y)) x v =
      logPair δ (F x) (Matrix.of fun i j => fderiv ℝ (fun y => (F y * (F y)ᵀ) i j) x v) := by
  rw [(potential_hasFDerivAt hd hg).fderiv]
  simp only [logPair_sum, Matrix.of_apply, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]

theorem potential_hasDerivAt {δ s : ℝ} {F : ℝ → Matrix I J ℝ} {D : Matrix I I ℝ}
    (hd : 0 < δ) (hg : ∀ i j, HasDerivAt (fun t => (F t * (F t)ᵀ) i j) (D i j) s) :
    HasDerivAt (fun t => potential δ (F t)) (logPair δ (F s) D) s := by
  simpa only [logPair_sum, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_apply_one_eq_deriv, fun i j => (hg i j).deriv] using
    (potential_hasFDerivAt (F := F) hd (fun i j => (hg i j).differentiableAt)).hasDerivAt

end Entangled.Spectral
