module

public import Entangled.Adjacent
public import Entangled.DyadicReduction

/-!
# Conditioning on the digit of the common endpoint

For a path with edges `ij` and `ik`, fix the shared digit at `i`. Each
leaf digit is then uniform. Nothing requires the two leaves to be
conditionally independent. Here the probability on digit vectors is used
only to average the potentials. Local integrals use the uniform interval laws.
-/

@[expose] public noncomputable section
namespace Entangled.PathDigits
open MeasureTheory Set
open scoped ENNReal

variable {V E : Type} {q : ℕ}

def μ (i : V) (t : Path V q) : Measure ℝ := cell (base t i) (width t)

def child (i : V) (t : Path V q) (l : Fin q) : Measure ℝ :=
  μ i ((fun _ => l) :: t)

theorem prob (hq : 2 ≤ q) (i : V) (t : Path V q) : IsProbabilityMeasure (μ i t) :=
  cell_probability _ (width_pos t hq)

theorem split (hq : 2 ≤ q) (i : V) (t : Path V q) :
    μ i t = ∑ l : Fin q, ENNReal.ofReal (q : ℝ)⁻¹ • child i t l := by
  ext s hs
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, child, μ, base, width]
  rw [← Finset.mul_sum, cell_split _ (width_pos t hq) hq s hs, ENNReal.ofReal_inv_of_pos hq',
    ENNReal.ofReal_natCast, ← mul_assoc, ENNReal.inv_mul_cancel _ (ENNReal.natCast_ne_top q),
    one_mul]
  exact Nat.cast_ne_zero.mpr (by omega)

theorem integrate {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hq : 2 ≤ q) (i : V) (t : Path V q) (f : ℝ → B) (hf : Integrable f (μ i t)) :
    (∫ x, f x ∂μ i t) = ∑ l : Fin q, (q : ℝ)⁻¹ • ∫ x, f x ∂child i t l := by
  rw [split hq i t, integrable_finsetSum_measure] at hf
  rw [split hq i t, integral_finsetSum_measure hf]
  exact Finset.sum_congr rfl fun l _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

def cond (i : V) (w : Digit V q → ℝ) (l : Fin q) (d : Digit V q) : ℝ :=
  if d i = l then (q:ℝ) * w d else 0

theorem cond_nonneg (i : V) (w : Digit V q → ℝ) (hw : ∀ d, 0 ≤ w d) (l : Fin q) :
    ∀ d, 0 ≤ cond i w l d := by
  intro d
  unfold cond
  split
  · exact mul_nonneg (by positivity) (hw d)
  · exact le_rfl

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem cond_leaf (G : Graph V E) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (l k : Fin q) :
    (∑ d, if d j = k then cond i (w t) l d else 0) = (q:ℝ)⁻¹ := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 from Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt l.isLt))
  calc
    _ = (q:ℝ) * ∑ d, if (d i,d j) = (l,k) then w t d else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by
        by_cases hd : d j = k <;> simp [cond, hd, mul_ite]
    _ = _ := by rw [law_oriented G w hw i j hij t]; field_simp

theorem cond_sum {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : Graph V E) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (l : Fin q) (g : Fin q → B) :
    (∑ d, cond i (w t) l d • g (d j)) = ∑ k, (q:ℝ)⁻¹ • g k := by
  calc
    _ = ∑ k, (∑ d, if d j = k then cond i (w t) l d else 0) • g k := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      simp [ite_smul]
    _ = _ := by simp_rw [cond_leaf G w hw i j hij t l]

theorem cond_prob (G : Graph V E) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (l : Fin q) :
    (∑ d, cond i (w t) l d) = 1 := by
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 from Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt l.isLt))
  simpa [smul_eq_mul, mul_inv_cancel₀ hq] using
    cond_sum G w hw i j hij t l (fun _ => (1:ℝ))

/-- The expected values on the `q` shared subintervals recombine to
the expectation on child boxes under the original law. -/
theorem recombine (hq : 2 ≤ q) (i : V) (t : Path V q) (w : Digit V q → ℝ)
    (g : Digit V q → ℝ → ℝ) (hg : ∀ l d, Integrable (g d) (child i t l)) :
    (∑ l, (q:ℝ)⁻¹ * ∫ x, ∑ d, cond i w l d * g d x ∂child i t l) =
      ∑ d, w d * ∫ x, g d x ∂μ i (d :: t) := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have he (l : Fin q) : (∫ x, ∑ d, cond i w l d * g d x ∂child i t l) =
      ∑ d, cond i w l d * ∫ x, g d x ∂child i t l := by
    rw [integral_finsetSum _ (fun d _ => (hg l d).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (d i)]
  · change _ = w d * ∫ x, g d x ∂child i t (d i)
    simp only [cond, ite_true]
    field_simp
  · intro l _ hl
    simp [cond, Ne.symm hl]
  · simp

theorem cond_integrate {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : Graph V E) (hq : 2 ≤ q) (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (i j : V) (hij : Joined G i j) (t : Path V q) (l : Fin q)
    (g : ℝ → B) (hg : Integrable g (μ j t)) :
    (∑ d, cond i (w t) l d • ∫ y, g y ∂μ j (d :: t)) = ∫ y, g y ∂μ j t := by
  rw [integrate hq j t g hg]
  exact cond_sum G w hw i j hij t l (fun k => ∫ y, g y ∂child j t k)

/-- The average of the modulus of the leaf input, at fixed common variable. -/
def density (j : V) (F : SimpleFunc Plane ℂ) (t : Path V q) (x : ℝ) : ℝ :=
  ∫ y, ‖F (x,y)‖ ∂μ j t

def modulated (j : V) (F : SimpleFunc Plane ℂ) (σ : Path V q → V → Fin q → ℂ)
    (t : Path V q) (x : ℝ) : ℂ :=
  ∫ y, F (x,y) * digitFn (base t j) (width t) (σ t j) y ∂μ j t

omit [Fintype V] [DecidableEq V] in
theorem leaf_int (hq : 2 ≤ q) (j : V) (F : SimpleFunc Plane ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (t : Path V q) (x : ℝ) : Integrable (fun y => F (x,y)) (μ j t) := by
  have := prob hq j t
  exact (integrable_const (1:ℝ)).mono'
    (F.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hF _)

omit [Fintype V] [DecidableEq V] in
theorem density_nonneg (j : V) (F : SimpleFunc Plane ℂ) (t : Path V q) (x : ℝ) :
    0 ≤ density j F t x := integral_nonneg fun _ => norm_nonneg _

omit [Fintype V] [DecidableEq V] in
theorem density_le (hq : 2 ≤ q) (j : V) (F : SimpleFunc Plane ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (t : Path V q) (x : ℝ) : density j F t x ≤ 1 := by
  have := prob hq j t
  simpa [density] using integral_mono (leaf_int hq j F hF t x).norm
    (integrable_const (1:ℝ)) (fun _ => hF _)

omit [Fintype V] [DecidableEq V] in
theorem mean_le (j : V) (F : SimpleFunc Plane ℂ) (t : Path V q) (x : ℝ) :
    ‖rowMean j F t x‖ ≤ density j F t x :=
  norm_integral_le_integral_norm _

omit [Fintype V] [DecidableEq V] in
theorem density_child_le (hq : 2 ≤ q) (j : V) (F : SimpleFunc Plane ℂ)
    (hF : ∀ y, ‖F y‖ ≤ 1) (t : Path V q) (x : ℝ) (d : Digit V q) :
    density j F (d :: t) x ≤ (q:ℝ) * density j F t x := by
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  unfold density
  rw [integrate hq j t _ (leaf_int hq j F hF t x).norm, Finset.mul_sum]
  have hb (l : Fin q) : 0 ≤ (q : ℝ) * ((q:ℝ)⁻¹ • ∫ y, ‖F (x,y)‖ ∂child j t l) := by
    rw [smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _))
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ (d j)))
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hq', one_mul]
  exact le_rfl

/-- Only the original uniform cancellation of the leaf coefficient is used,
even after conditioning on the digit of the shared coordinate. -/
theorem modulated_variance (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w) (i j : V) (hij : Joined G i j)
    (F : SimpleFunc Plane ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (σ : Path V q → V → Fin q → ℂ) (P : Set V) (hs : Signs P σ) (hj : j ∈ P)
    (t : Path V q) (l : Fin q) (x : ℝ) :
    ‖modulated j F σ t x‖ ^ 2 ≤
      ∑ d, cond i (w t) l d * ‖rowMean j F (d :: t) x - rowMean j F t x‖^2 := by
  have hm := cond_integrate G hq w hw i j hij t l _ (leaf_int hq j F hF t x)
  rw [variance_identity _ (cond_prob G w hw i j hij t l) (fun d => rowMean j F (d :: t) x)
    (rowMean j F t x) hm]
  have h := cond_sum G w hw i j hij t l (fun k => ‖∫ y, F (x,y) ∂child j t k‖ ^ 2)
  simp only [smul_eq_mul] at h
  exact (digit_variance hq (base t j) (width_pos t hq) _ (leaf_int hq j F hF t x) (σ t j)
    (hs.bound t j) (hs.cancel t j hj)).trans_eq (congrArg (· - ‖rowMean j F t x‖ ^ 2) h.symm)

omit [Fintype V] [DecidableEq V] in
theorem density_meas (hq : 2 ≤ q) (j : V) (F : SimpleFunc Plane ℂ) (t : Path V q) :
    Measurable (density j F t) := by
  have := prob hq j t
  exact (F.measurable.norm.stronglyMeasurable.integral_prod_right' (ν := μ j t)).measurable

omit [Fintype V] [DecidableEq V] in
theorem mean_meas (hq : 2 ≤ q) (j : V) (F : SimpleFunc Plane ℂ) (t : Path V q) :
    Measurable (rowMean j F t) := by
  have := prob hq j t
  exact (F.measurable.stronglyMeasurable.integral_prod_right' (ν := μ j t)).measurable

omit [Fintype V] [DecidableEq V] in
theorem density_int (hq : 2 ≤ q) (i j : V) (F : SimpleFunc Plane ℂ) (hF : ∀ y, ‖F y‖ ≤ 1)
    (s t : Path V q) : Integrable (density j F s) (μ i t) := by
  have := prob hq i t
  refine (integrable_const (1:ℝ)).mono' (density_meas hq j F s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (density_nonneg j F s x)]
  exact density_le hq j F hF s x

theorem square_prob : IsProbabilityMeasure square := by
  have := cell_probability 0 zero_lt_one
  unfold square
  infer_instance

/-- At every generation the integrated absolute leaf mean is bounded
by the area of its support. This uses the original pair law. -/
theorem density_level (G : Graph V E) (hq : 2 ≤ q)
    (w : Path V q → Digit V q → ℝ) (hw : Law G w)
    (e : E) (S : Set Plane) (hS : MeasurableSet S)
    (F : SimpleFunc Plane ℂ) (hF : ∀ y, ‖F y‖ ≤ 1) (hz : ∀ y, y ∉ S → F y = 0)
    (N : ℕ) :
    level w N [] (fun t => ∫ x, density (G.right e) F t x ∂μ (G.left e) t) ≤ square.real S := by
  let f (z : Plane) := ‖F z‖
  let H (t : Path V q) := ∫ x, f (edge G e x) ∂boxMeasure t
  have hm : Measurable f := F.measurable.norm
  have hint (ν : Measure Plane) [IsFiniteMeasure ν] : Integrable f ν := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hF x
  have hi (s : Path V q) : Integrable (f ∘ edge G e) (boxMeasure s) := by
    have := box_probability hq s
    exact (hint ((boxMeasure s).map (edge G e))).comp_measurable (measurable_edge G e)
  have he (t : Path V q) :
      (∫ x, density (G.right e) F t x ∂μ (G.left e) t) = H t := by
    have := prob hq (G.left e) t
    have := prob hq (G.right e) t
    unfold H
    rw [← integral_map (measurable_edge G e).aemeasurable hm.aestronglyMeasurable, box_edge G hq]
    exact (integral_prod f (hint ((μ (G.left e) t).prod (μ (G.right e) t)))).symm
  have hav (t : Path V q) : (∑ d, w t d * H (d :: t)) = H t :=
    conditional_edge G hq w hw e f hi hm.aestronglyMeasurable t
  have hroot : level w N [] H = H [] := by
    induction N with
    | zero => rfl
    | succ n ih =>
      rw [level_last]
      simp_rw [hav]
      exact ih
  simp_rw [he, hroot]
  have := square_prob
  have h₀ : H [] = ∫ z, f z ∂square := by
    unfold H
    rw [← integral_map (measurable_edge G e).aemeasurable hm.aestronglyMeasurable, box_edge G hq]
    rfl
  rw [h₀]
  refine (integral_mono (hint square) ((integrable_const (1:ℝ)).indicator hS) ?_).trans_eq ?_
  · intro x
    by_cases h : x ∈ S
    · simpa [f, h] using hF x
    · simp [f, h, hz x h]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

/-- Integrate a conditional Bellman inequality over the common coordinate.
The common digit law is absorbed by the change of interval, and then the
usual box telescope applies. -/
theorem integral_telescope (hq : 2 ≤ q) (w : Path V q → Digit V q → ℝ)
    (hw : ∀ t d, 0 ≤ w t d) (i : V) (Q Φ : Path V q → ℝ → ℝ)
    (hQ : ∀ t, Integrable (Q t) (μ i t))
    (hΦ : ∀ s t : Path V q, Integrable (Φ s) (μ i t)) (hn : ∀ t x, 0 ≤ Φ t x)
    (hstep : ∀ t l x, Q t x ≤
      (∑ d, cond i (w t) l d * Φ (d :: t) x) - Φ t x)
    (N : ℕ) :
    (∑ n ∈ Finset.range N, level w n [] (fun t => ∫ x, Q t x ∂μ i t)) ≤
      level w N [] (fun t => ∫ x, Φ t x ∂μ i t) := by
  refine (tree_telescope hw N _ _ ?_).trans (sub_le_self _ (integral_nonneg (hn [])))
  intro t _
  rw [le_sub_iff_add_le, ← integral_add (hQ t) (hΦ t t),
    integrate hq i t (fun x => Q t x + Φ t x) ((hQ t).add (hΦ t t)),
    ← recombine hq i t (w t) (fun d => Φ (d :: t)) (fun l d => hΦ _ _)]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h₁ : ∀ d, Integrable (fun x => cond i (w t) l d * Φ (d :: t) x) (child i t l) :=
    fun d => (hΦ _ _).const_mul _
  have h₂ : Integrable (fun x => Q t x + Φ t x) (child i t l) := by
    have ha := (hQ t).add (hΦ t t)
    rw [split hq i t, integrable_finsetSum_measure] at ha
    exact (integrable_smul_measure
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < (q:ℝ)⁻¹)).ne' ENNReal.ofReal_ne_top).mp
      (ha l (Finset.mem_univ _))
  exact integral_mono h₂ (integrable_finsetSum _ (fun d _ => h₁ d))
    (fun x => le_sub_iff_add_le.mp (hstep t l x))

end Entangled.PathDigits
