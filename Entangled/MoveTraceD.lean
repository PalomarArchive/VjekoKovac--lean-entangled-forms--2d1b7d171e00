module

public import Entangled.MoveTraceKernel

/-!
# The derivative of the logarithm on families of Gram matrices

The resolvent bound supplies an integrable majorant for the coefficients of
the log increment at every positive regularization. The loose dimension-dependent
constant here is used for convergence on a fixed matrix space only. The
identity for the derivative has no such factor.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset MeasureTheory Set Filter Asymptotics
open scoped Topology

variable {I J X : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
theorem entryMass_tendsto {X : Type*} {L : Filter X} {M : X → Matrix I I ℝ} {D : Matrix I I ℝ}
    (h : ∀ i j, Tendsto (fun u => M u i j) L (𝓝 (D i j))) :
    Tendsto (fun u => entryMass (M u)) L (𝓝 (entryMass D)) := by
  unfold entryMass
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h i j).abs

theorem logResolvent_continuousAt {X : Type*} [TopologicalSpace X] {s : X} {F : X → Matrix I J ℝ}
    (h : ∀ i j, ContinuousAt (fun u => (F u * (F u)ᵀ) i j) s)
    {t : ℝ} (ht : 0 < t) (i j : I) :
    ContinuousAt (fun u => logResolvent (F u) t i j) s := by
  let D (u : X) := F s * (F s)ᵀ - F u * (F u)ᵀ
  have hc : Tendsto (fun u => entryMass (D u)) (𝓝 s) (𝓝 0) := by
    have hh : ∀ k l, Tendsto (fun u => D u k l) (𝓝 s) (𝓝 ((0 : Matrix I I ℝ) k l)) := by
      intro k l
      simpa only [D, Matrix.sub_apply, Matrix.zero_apply, sub_self] using
        (tendsto_const_nhds (x := (F s * (F s)ᵀ) k l) |>.sub (h k l).tendsto)
    simpa [entryMass] using entryMass_tendsto hh
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hw := hc.const_mul (((Fintype.card I : ℝ) * t⁻¹)^2)
  rw [mul_zero] at hw
  refine squeeze_zero (fun u => norm_nonneg _) (fun u => ?_) hw
  rw [Real.norm_eq_abs, ← Matrix.sub_apply, logResolvent_sub (F u) (F s) ht]
  exact logResolvent_bound _ _ _ ht _ _

/-- Entrywise integral formula for the derivative, with the Gram
perturbation in the original coordinates. -/
def logDifferential (δ : ℝ) (A : Matrix I J ℝ) (D : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∫ t in Ioi δ, (logResolvent A t * D * logResolvent A t) i j

/-- Evaluate the resulting bilinear form using just one orthonormal
basis at the point of differentiation. -/
theorem hsDot_logResolvent (A : Matrix I J ℝ) (D V : Matrix I I ℝ) (t : ℝ) :
    hsDot (logResolvent A t * D * logResolvent A t) V =
    (density (spectrumOf A) (rotate A * (D + V) * (rotate A)ᵀ) t -
      density (spectrumOf A) (rotate A * (D - V) * (rotate A)ᵀ) t) / 4 := by
  let U := rotate A
  let T := diagonal (fun k => (t + spectrumOf A k)⁻¹)
  have h : logResolvent A t * D * logResolvent A t =
      Uᵀ * (T * (U * D * Uᵀ) * T) * U := by
    simp only [logResolvent, U, T, Matrix.mul_assoc]
  rw [h, hsDot_right, hsDot_left, transpose_transpose, ← Matrix.mul_assoc U V,
      hsDot_sum]
  simp only [density, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.add_apply, Matrix.sub_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold integrand T U
  rw [mul_diagonal, diagonal_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem logDifferential_pair {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) (D V : Matrix I I ℝ) :
    hsDot (logDifferential δ A D) V = polarization δ A D V := by
  let f (t : ℝ) := logResolvent A t * D * logResolvent A t
  have hi (i j : I) : IntegrableOn (fun t => f t i j * V i j) (Ioi δ) :=
    (logResolvent_integrable hd A A D i j).mul_const _
  have den (X : Matrix I I ℝ) :
      gramHessian δ A X = ∫ t in Ioi δ, density (spectrumOf A) (rotate A * X * (rotate A)ᵀ) t :=
    hessian_density _ _ _
  have hden (X : Matrix I I ℝ) :
      IntegrableOn (density (spectrumOf A) (rotate A * X * (rotate A)ᵀ)) (Ioi δ) :=
    density_integrable hd (spectrum_nonneg A) _
  calc
    _ = ∫ t in Ioi δ, hsDot (f t) V := by
      simp only [hsDot_sum, logDifferential, Matrix.of_apply]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      refine sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hi i j)]
      exact sum_congr rfl fun j _ => (integral_mul_const _ _).symm
    _ = _ := by
      simp only [f, hsDot_logResolvent, polarization, den, ← integral_sub (hden _) (hden _),
        integral_div]

/-- Coefficient of the (k,l) Gram increment in the (i,j) log increment. -/
def logCoeff (δ : ℝ) (A B : Matrix I J ℝ) (i j k l : I) : ℝ :=
  ∫ t in Ioi δ, logResolvent A t i k * logResolvent B t l j

private theorem logCoeff_bound (A B : Matrix I J ℝ) {t : ℝ} (ht : 0 < t)
    (i j k l : I) :
    ‖logResolvent A t i k * logResolvent B t l j‖ ≤
      integrand 0 0 ((Fintype.card I : ℝ)^2) t := by
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (logResolvent_abs A ht i k) (logResolvent_abs B ht l j)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  simp only [integrand, add_zero, div_eq_mul_inv, mul_inv]
  ring

private theorem logCoeff_integrable {δ : ℝ} (hd : 0 < δ)
    (A B : Matrix I J ℝ) (i j k l : I) :
    IntegrableOn (fun t => logResolvent A t i k * logResolvent B t l j) (Ioi δ) := by
  refine (integrable_entry hd le_rfl le_rfl (sq_nonneg (Fintype.card I : ℝ))).mono' ?_ ?_
  · simp only [logResolvent_entry]
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact logCoeff_bound A B (hd.trans ht) i j k l

theorem logCoeff_continuousAt [TopologicalSpace X] [FirstCountableTopology X]
    {δ : ℝ} (hd : 0 < δ) {F G : X → Matrix I J ℝ} {x : X}
    (hf : ∀ i j, ContinuousAt (fun y => (F y * (F y)ᵀ) i j) x)
    (hg : ∀ i j, ContinuousAt (fun y => (G y * (G y)ᵀ) i j) x)
    (i j k l : I) :
    ContinuousAt (fun y => logCoeff δ (F y) (G y) i j k l) x := by
  unfold ContinuousAt logCoeff
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun y => (logCoeff_integrable hd (F y) (G y) i j k l).aestronglyMeasurable)
    ?_ (integrable_entry hd le_rfl le_rfl (sq_nonneg (Fintype.card I : ℝ))) ?_
  · refine Eventually.of_forall fun y => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact logCoeff_bound (F y) (G y) (hd.trans ht) i j k l
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (logResolvent_continuousAt hf (hd.trans ht) i k).tendsto.mul
      (logResolvent_continuousAt hg (hd.trans ht) l j).tendsto

theorem logCoeff_sum {δ : ℝ} (hd : 0 < δ) (A B : Matrix I J ℝ)
    (D : Matrix I I ℝ) (i j : I) :
    (∫ t in Ioi δ, (logResolvent A t * D * logResolvent B t) i j) =
    ∑ l, ∑ k, logCoeff δ A B i j k l * D k l := by
  let f (l k : I) (t : ℝ) := logResolvent A t i k * logResolvent B t l j * D k l
  have hi (l k : I) : IntegrableOn (f l k) (Ioi δ) :=
    (logCoeff_integrable hd A B i j k l).mul_const _
  calc
    _ = ∫ t in Ioi δ, ∑ l, ∑ k, f l k t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [Matrix.mul_apply, Finset.sum_mul, f]
      exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => mul_right_comm _ _ _
    _ = _ := by
      rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => hi l k))]
      refine sum_congr rfl fun l _ => ?_
      rw [integral_finsetSum _ (fun k _ => hi l k)]
      exact sum_congr rfl fun k _ => integral_mul_const _ _


theorem polarization_continuousAt [TopologicalSpace X] [FirstCountableTopology X]
    {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {D V : X → Matrix I I ℝ} {x : X}
    (hf : ∀ i j, ContinuousAt (fun y => (F y * (F y)ᵀ) i j) x)
    (hd' : ∀ i j, ContinuousAt (fun y => D y i j) x)
    (hv : ∀ i j, ContinuousAt (fun y => V y i j) x) :
    ContinuousAt (fun y => polarization δ (F y) (D y) (V y)) x := by
  simp only [← logDifferential_pair hd, hsDot_sum, logDifferential, Matrix.of_apply,
    logCoeff_sum hd, ContinuousAt]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun k _ =>
      (logCoeff_continuousAt hd hf hf i j k l).tendsto.mul (hd' k l).tendsto).mul (hv i j).tendsto

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem weighted_increment {a g : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hg : DifferentiableAt ℝ g x) :
    HasFDerivAt (fun y => a y * (g y - g x)) (a x • fderiv ℝ g x) x := by
  have ha' : (fun y => a y - a x) =o[𝓝 x] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using ha.tendsto.sub_const (a x))
  have h := ha'.smul_isBigO hg.isBigO_sub
  simp only [one_smul, smul_eq_mul] at h
  apply HasFDerivAt.of_isLittleO
  refine (h.add (hg.hasFDerivAt.isLittleO.const_mul_left (a x))).congr ?_ (fun _ => rfl)
  intro y
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

theorem logMatrix_hasFDerivAt {δ : ℝ} (hd : 0 < δ) {F : X → Matrix I J ℝ} {x : X}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => (F y * (F y)ᵀ) i j) x) (i j : I) :
    HasFDerivAt (fun y => logMatrix δ (F y) i j)
      (∑ l, ∑ k, logCoeff δ (F x) (F x) i j k l •
        fderiv ℝ (fun y => (F y * (F y)ᵀ) k l) x) x := by
  have he : (fun y => logMatrix δ (F y) i j) = fun y =>
      logMatrix δ (F x) i j + ∑ l, ∑ k, logCoeff δ (F x) (F y) i j k l *
       ((F y * (F y)ᵀ) k l - (F x * (F x)ᵀ) k l) := by
    funext y
    rw [add_comm, ← sub_eq_iff_eq_add, logMatrix_sub hd, logCoeff_sum hd]
    simp only [Matrix.sub_apply]
  rw [he]
  refine HasFDerivAt.const_add _ (HasFDerivAt.fun_sum fun l _ =>
    HasFDerivAt.fun_sum fun k _ => ?_)
  exact weighted_increment
    (logCoeff_continuousAt (F := fun _ => F x) (G := F) hd (fun _ _ => continuousAt_const)
      (fun i j => (hg i j).continuousAt) i j k l) (hg k l)

theorem logMatrix_hasDerivAt {δ s : ℝ} (hd : 0 < δ) {F : ℝ → Matrix I J ℝ}
    {D : Matrix I I ℝ} (hg : ∀ i j, HasDerivAt (fun u => (F u * (F u)ᵀ) i j) (D i j) s)
    (i j : I) :
    HasDerivAt (fun u => logMatrix δ (F u) i j) (logDifferential δ (F s) D i j) s := by
  simpa only [logDifferential, Matrix.of_apply, logCoeff_sum hd, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv, fun k l => (hg k l).deriv] using
    (logMatrix_hasFDerivAt (F := F) hd (fun k l => (hg k l).differentiableAt) i j).hasDerivAt

end Entangled.Spectral
