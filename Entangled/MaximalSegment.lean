module

public import Entangled.MaximalWeak
public import Entangled.PathDigits

/-!
# Interpolation from parent to child

Freeze the weights while passing to a child, then move them along the
straight segment in §5. Both required average inequalities persist with
the factor q. Separately, the total variation of the changed densities
is bounded directly in terms of the motion already summed in §5.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ s : ℝ} {i j a b : V}

/-- One child of any coordinate has density q relative to the parent
on its subinterval. This holds even for zero-probability digit vectors. -/
theorem child_le (hq : 2 ≤ q) (i : V) (t : Path V q) (d : Digit V q)
    {f : ℝ → ℝ} (hf : Integrable f (I i t)) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂I i (d::t)) ≤ q * ∫ x, f x ∂I i t := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he : (∫ x, f x ∂I i t) =
      ∑ l : Fin q, (q : ℝ)⁻¹ * ∫ x, f x ∂PathDigits.child i t l :=
    PathDigits.integrate hq i t f hf
  rw [he, ← inv_mul_le_iff₀ hq']
  exact Finset.single_le_sum (f := fun l => (q : ℝ)⁻¹ * ∫ x, f x ∂PathDigits.child i t l)
    (fun _ _ => mul_nonneg (by positivity) (integral_nonneg hn)) (Finset.mem_univ (d i))

theorem row_parent (hq : 2 ≤ q) (hu : UnitBound u) (j : V) (τ : ℝ)
    (t : Path V q) (d : Digit V q) (x : ℝ) :
    row u j (d::t) x ≤ q * W u j τ t x := by
  have := prob hq j t
  have h : Integrable (fun y => u (x,y)) (I j t) := by
    refine (integrable_const (1:ℝ)).mono'
      (hu.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hu.lo _)]
    exact hu.hi _
  exact (child_le hq j t d h (fun _ => hu.lo _)).trans
    (mul_le_mul_of_nonneg_left (W_dom _ _ _ _ _) (by positivity))

theorem W_parent (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) :
    (∫ x, W u j τ t x ∂I i (d::t)) ≤ q * m u i j τ t :=
  (child_le hq i t d (W_int hq hu ht hs i j t t) (fun x => (W_pos _ _ ht t x).le)).trans
    (mul_le_mul_of_nonneg_left (W_mean_le_m _ _ _ _ _) (by positivity))

/-- Linear interpolation of a scalar or of a pointwise weight. -/
def blend (s r₀ r₁ : ℝ) : ℝ := (1-s) * r₀ + s * r₁

theorem blend_mono {r₀ r₁ c₀ c₁ : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (h₀ : r₀ ≤ c₀)
    (h₁ : r₁ ≤ c₁) : blend s r₀ r₁ ≤ blend s c₀ c₁ :=
  add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left h₁ hs.1)

theorem blend_ge {r₀ r₁ : ℝ} (hs : 0 ≤ s) (h : r₀ ≤ r₁) : r₀ ≤ blend s r₀ r₁ := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left h hs]

theorem blend_le {r₀ r₁ : ℝ} (hs : s ≤ 1) (h : r₀ ≤ r₁) : blend s r₀ r₁ ≤ r₁ := by
  unfold blend
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)]

theorem row_segment (hq : 2 ≤ q) (hu : UnitBound u) (j : V) (τ : ℝ)
    (t : Path V q) (d : Digit V q) (h : 0 ≤ s) (x : ℝ) :
    row u j (d::t) x ≤ q * blend s (W u j τ t x) (W u j τ (d::t) x) :=
  (row_parent hq hu j τ t d x).trans
    (mul_le_mul_of_nonneg_left (blend_ge h (W_mono _ _ _ t d x)) (by positivity))

theorem W_segment_aux (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) (h : s ∈ Icc (0:ℝ) 1) {r₀ r₁ : ℝ}
    (h₀ : (∫ x, W u j τ t x ∂I i t) ≤ r₀)
    (h₁ : (∫ x, W u j τ (d::t) x ∂I i (d::t)) ≤ r₁) :
    (∫ x, blend s (W u j τ t x) (W u j τ (d::t) x) ∂I i (d::t)) ≤ q * blend s r₀ r₁ := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have h₀' := (child_le hq i t d (W_int hq hu ht hs i j t t) (fun x => (W_pos _ _ ht t x).le)).trans
    (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have hr₁ := (integral_nonneg (fun x => (W_pos u j ht (d::t) x).le)).trans h₁
  have h₁' := h₁.trans (le_mul_of_one_le_left hr₁ hq')
  have h₂ := blend_mono h h₀' h₁'
  unfold blend at h₂ ⊢
  rw [integral_add ((W_int hq hu ht hs i j t _).const_mul _)
    ((W_int hq hu ht hs i j (d::t) _).const_mul _), integral_const_mul, integral_const_mul]
  exact h₂.trans_eq (by ring)

theorem W_segment (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) (h : s ∈ Icc (0:ℝ) 1) :
    (∫ x, blend s (W u j τ t x) (W u j τ (d::t) x) ∂I i (d::t)) ≤
      q * blend s (m u i j τ t) (m u i j τ (d::t)) :=
  W_segment_aux hq hu ht hs i j t d h (W_mean_le_m _ _ _ _ _) (W_mean_le_m _ _ _ _ _)

theorem W_swap_segment (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) (h : s ∈ Icc (0:ℝ) 1) :
    (∫ x, blend s (W (u ∘ Prod.swap) i τ t x) (W (u ∘ Prod.swap) i τ (d::t) x) ∂I j (d::t)) ≤
      q * blend s (m u i j τ t) (m u i j τ (d::t)) :=
  W_segment_aux hq hu.swap ht hs j i t d h
    (W_swap_mean_le_m _ _ _ _ _) (W_swap_mean_le_m _ _ _ _ _)

variable [DecidableEq V]

/-- At admissible inputs both weighted Schur integrals exist for every
fixed coordinate, independently of any exceptional-set conventions. -/
theorem schur_integrable (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    {U : Plane → ℂ} (hm : Measurable U) (hU : ∀ z, ‖U z‖ = u z)
    (a b : V) (t : Path V q) :
    (∀ x, Integrable (fun y => ‖S u U a b τ t (x,y)‖ * γ u a b τ t b y) (I b t)) ∧
    (∀ y, Integrable (fun x => ‖S u U a b τ t (x,y)‖ * γ u a b τ t a x) (I a t)) := by
  have hm' := S_meas hq hu hm a b τ t
  have h (z : Plane) : ‖‖S u U a b τ t z‖‖ ≤ 4 / τ^2 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact S_bound hq hu hU ht hs a b t z
  constructor
  · intro x
    simp_rw [mul_comm _ (γ _ _ _ _ _ _ _)]
    exact (γ_int hq hu ht hs a b t b).mul_bdd
      (hm'.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => h (x,y))
  · intro y
    simp_rw [mul_comm _ (γ _ _ _ _ _ _ _)]
    exact (γ_int hq hu ht hs a b t a).mul_bdd
      (hm'.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => h (x,y))

private theorem variation_scalar {r R x y : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    R * |y/R - x/r| ≤ (y-x) + (R-r)*(x/r) := by
  have hR := hr.trans_le hrR
  rw [← abs_of_pos hR, ← abs_mul, abs_of_pos hR, mul_sub, mul_div_cancel₀ _ hR.ne']
  have he : y - R * (x/r) = (y-x) - (R-r)*(x/r) := by field_simp; ring
  rw [he]
  exact (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hrR) (div_nonneg hx hr.le))])

omit [DecidableEq V] in
private theorem variation_bound (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hm : (∫ x, W u j τ t x ∂I i t) ≤ r) :
    R * (∫ x, |W u j τ (d::t) x / R - W u j τ t x / r| ∂I i (d::t)) ≤
      change u i j τ t d + (R - r) * q := by
  have h₀ := W_int hq hu ht hs i j t (d::t)
  have h₁ := W_int hq hu ht hs i j (d::t) (d::t)
  have h₂ : (∫ x, W u j τ t x / r ∂I i (d::t)) ≤ q := by
    rw [integral_div, div_le_iff₀ hr]
    exact (child_le hq i t d (W_int hq hu ht hs i j t t) (fun x => (W_pos _ _ ht t x).le)).trans
      (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ x, (W u j τ (d::t) x - W u j τ t x) + (R-r)*(W u j τ t x/r) ∂I i (d::t) :=
      integral_mono (((h₁.div_const R).sub (h₀.div_const r)).abs.const_mul R)
        ((h₁.sub h₀).add ((h₀.div_const r).const_mul _))
        (fun x => variation_scalar hr hrR (W_pos _ _ ht t x).le (W_mono _ _ _ _ _ _))
    _ ≤ _ := by
      have hs' : Integrable (fun x => W u j τ (d::t) x - W u j τ t x) (I i (d::t)) := h₁.sub h₀
      rw [integral_add hs' ((h₀.div_const r).const_mul _), integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hrR))

/-- Variation of either normalized density, at a single step. The ordinary
vertices incur no cost. -/
theorem density_variation (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (a b : V) (t : Path V q) (d : Digit V q) (i : V) :
    m u a b τ (d::t) * (∫ x, |γ u a b τ (d::t) i x - γ u a b τ t i x| ∂I i (d::t)) ≤
      q * motion u a b τ t d := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hp := m_pos u a b ht t
  have h := m_mono u a b τ t d
  have he := change_nonneg u a b τ t d
  have hf := change_nonneg (u ∘ Prod.swap) b a τ t d
  unfold γ
  split_ifs with ha hb
  · subst i
    apply (variation_bound hq hu ht hs a b t d hp h (W_mean_le_m _ _ _ _ _)).trans
    unfold motion
    linarith only [le_mul_of_one_le_left he hq', mul_nonneg (zero_le_one.trans hq') hf]
  · subst i
    apply (variation_bound hq hu.swap ht hs b a t d hp h (W_swap_mean_le_m _ _ _ _ _)).trans
    unfold motion
    linarith only [le_mul_of_one_le_left hf hq', mul_nonneg (zero_le_one.trans hq') he]
  · simpa using mul_nonneg (zero_le_one.trans hq') (motion_nonneg u a b τ t d)

variable [Fintype V] [Fintype E] {G : Graph V E} {p : Path V q → Digit V q → ℝ}

/-- The cumulative weighted variation is uniformly bounded in depth. -/
theorem density_variation_sum (hq : 2 ≤ q) (hp : Law G p) (hab : Joined G a b)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1/2) (i : V) (n : ℕ) :
    (∑ k ∈ Finset.range n, level p k [] (fun t => ∑ d, p t d *
      (m u a b τ (d::t) * ∫ x, |γ u a b τ (d::t) i x - γ u a b τ t i x| ∂I i (d::t)))) ≤
        q * (16 * log (2 / τ)^2 * ∫ z, u z ∂square) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (motion_sum hq hp hab hu ht hs n)
    (Nat.cast_nonneg q))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← level_mul]
  refine level_mono hp.nonneg k [] fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [mul_left_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_left (density_variation hq hu ht (by linarith) a b t d i)
    (hp.nonneg _ _)

end Entangled.Maximal
