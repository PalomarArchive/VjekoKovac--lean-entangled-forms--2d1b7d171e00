module

public import Entangled.RowSum

/-!
# The running maxima of §5 and their logarithmic costs

The weights are exactly the ones in the paper. We use a Bellman estimate
for the two successive maxima instead of integrating two distribution
functions. For a conditional average `r` with running maximum `W`, a step
can increase `W` only when the new average equals the new maximum. The
inequality `ΔW ≤ r_new Δlog W` gives the supermartingale used below.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real
open scoped ENNReal

/-- A measurable nonnegative kernel bounded everywhere by one. -/
structure UnitBound (u : Plane → ℝ) : Prop where
  meas : Measurable u
  lo : ∀ z, 0 ≤ u z
  hi : ∀ z, u z ≤ 1

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ : ℝ}

theorem UnitBound.swap (h : UnitBound u) : UnitBound (u ∘ Prod.swap) :=
  ⟨h.meas.comp measurable_swap, fun _ => h.lo _, fun _ => h.hi _⟩

theorem UnitBound.integrable (h : UnitBound u) (μ : Measure Plane) [IsFiniteMeasure μ] :
    Integrable u μ :=
  (integrable_const (1 : ℝ)).mono' h.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (h.lo z)]; exact h.hi _)

/-- Uniform measure on a coordinate of the box. -/
def I (i : V) (t : Path V q) : Measure ℝ := cell (base t i) (width t)

theorem prob (hq : 2 ≤ q) (i : V) (t : Path V q) : IsProbabilityMeasure (I i t) :=
  cell_probability _ (width_pos t hq)

def row (u : Plane → ℝ) (j : V) (t : Path V q) (x : ℝ) : ℝ :=
  ∫ y, u (x,y) ∂I j t

theorem row_meas (hq : 2 ≤ q) (hu : UnitBound u) (j : V) (t : Path V q) :
    Measurable (row u j t) := by
  have := prob hq j t
  exact (hu.meas.stronglyMeasurable.integral_prod_right' (ν := I j t)).measurable

theorem row_nonneg (hu : UnitBound u) (j : V) (t : Path V q) (x : ℝ) :
    0 ≤ row u j t x :=
  integral_nonneg fun _ => hu.lo _

theorem row_le (hq : 2 ≤ q) (hu : UnitBound u) (j : V) (t : Path V q) (x : ℝ) :
    row u j t x ≤ 1 := by
  have := prob hq j t
  have H := integral_mono_of_nonneg (μ := I j t) (f := fun y => u (x,y))
    (Filter.Eventually.of_forall fun _ => hu.lo _) (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun _ => hu.hi _)
  simpa [row] using H

/-- For an oriented distinguished edge ij this is the density numerator
at i. The density numerator at j uses the transpose of u. -/
def W (u : Plane → ℝ) (j : V) (τ : ℝ) : Path V q → ℝ → ℝ
  | [], x => max (τ / 2) (row u j ([] : Path V q) x)
  | d :: t, x => max (W u j τ t x) (row u j (d :: t) x)

theorem W_meas (hq : 2 ≤ q) (hu : UnitBound u) (j : V) (τ : ℝ) (t : Path V q) :
    Measurable (W u j τ t) := by
  induction t with
  | nil => exact measurable_const.max (row_meas hq hu j ([] : Path V q))
  | cons d t ih => exact ih.max (row_meas hq hu j (d :: t))

theorem W_dom (u : Plane → ℝ) (j : V) (τ : ℝ) (t : Path V q) (x : ℝ) :
    row u j t x ≤ W u j τ t x := by
  cases t <;> rw [W] <;> exact le_max_right _ _

theorem W_mono (u : Plane → ℝ) (j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) (x : ℝ) :
    W u j τ t x ≤ W u j τ (d :: t) x := by rw [W]; exact le_max_left _ _

theorem W_lo (u : Plane → ℝ) (j : V) (τ : ℝ) (t : Path V q) (x : ℝ) :
    τ / 2 ≤ W u j τ t x := by
  induction t with
  | nil => rw [W]; exact le_max_left _ _
  | cons d t ih => exact ih.trans (W_mono _ _ _ _ _ _)

theorem W_hi (hq : 2 ≤ q) (hu : UnitBound u) (ht : τ ≤ 1)
    (j : V) (t : Path V q) (x : ℝ) : W u j τ t x ≤ 1 := by
  induction t with
  | nil => rw [W]; exact max_le (by linarith) (row_le hq hu j _ _)
  | cons d t ih => rw [W]; exact max_le ih (row_le hq hu j _ _)

theorem W_pos (u : Plane → ℝ) (j : V) (ht : 0 < τ) (t : Path V q) (x : ℝ) :
    0 < W u j τ t x := (half_pos ht).trans_le (W_lo _ _ _ _ _)

/-- Average excess above the lower cutoff. -/
def J (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  (∫ x, W u j τ t x ∂I i t) - τ / 2

theorem W_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (s t : Path V q) : Integrable (W u j τ s) (I i t) := by
  have := prob hq i t
  refine (integrable_const (1 : ℝ)).mono' (W_meas hq hu j τ s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (W_pos u j ht s x).le]
  exact W_hi hq hu hs _ _ _

theorem J_nonneg (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : 0 ≤ J u i j τ t := by
  have := prob hq i t
  apply sub_nonneg.mpr
  simpa using integral_mono (integrable_const (τ / 2)) (W_int hq hu ht hs i j t t) (W_lo u j τ t)

theorem J_upper (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : J u i j τ t + τ / 2 ≤ 1 := by
  have := prob hq i t
  rw [J, sub_add_cancel]
  simpa using integral_mono (W_int hq hu ht hs i j t t) (integrable_const (1 : ℝ))
    (W_hi hq hu hs j t)

/-- Whenever a running maximum rises, a positive charge equal to at
least the new maximum covers the change in terms of its logarithm. -/
theorem log_cost {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : a < b → b ≤ c) :
    b - a ≤ c * (log b - log a) := by
  rcases hab.eq_or_lt with rfl | hh
  · simp
  have hb := ha.trans hh
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub b (a / b), mul_div_cancel₀ _ hb.ne'] at h'
  exact (show b - a ≤ b * (log b - log a) by linarith).trans
    (mul_le_mul_of_nonneg_right (hc hh) (sub_nonneg.mpr (Real.log_le_log ha hh.le)))

/-- The first Bellman potential, with the density frozen at s and
the pair of averaging cells taken at t. -/
def R (u : Plane → ℝ) (i j : V) (τ : ℝ) (s t : Path V q) : ℝ :=
  ∫ z : Plane, (W u j τ s z.1 - τ / 2) - u z * log (W u j τ s z.1)
    ∂(I i t).prod (I j t)

theorem R_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (s t : Path V q) :
    Integrable (fun z : Plane => (W u j τ s z.1 - τ / 2) - u z * log (W u j τ s z.1))
      ((I i t).prod (I j t)) := by
  have := prob hq i t
  have := prob hq j t
  have hm : Measurable (fun z : Plane => W u j τ s z.1) := (W_meas hq hu j τ s).comp measurable_fst
  have hl : Integrable (fun z : Plane => W u j τ s z.1) ((I i t).prod (I j t)) :=
    (W_int hq hu ht hs i j s t).comp_fst _
  refine (hl.sub (integrable_const _)).sub ((hu.integrable _).mul_bdd
    hm.log.aestronglyMeasurable (c := -log (τ/2)) ?_)
  apply Filter.Eventually.of_forall
  intro z
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonpos (log_nonpos (W_pos u j ht _ _).le (W_hi hq hu hs _ _ _))]
  exact neg_le_neg (log_le_log (half_pos ht) (W_lo _ _ _ _ _))

theorem R_formula (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (s t : Path V q) :
    R u i j τ s t =
      ∫ x, (W u j τ s x - τ/2) - row u j t x * log (W u j τ s x) ∂I i t := by
  have := prob hq j t
  have := prob hq i t
  rw [R, integral_prod _ (R_int hq hu ht hs i j s t)]
  apply integral_congr_ae
  filter_upwards [(hu.integrable ((I i t).prod (I j t))).prod_right_ae] with x hx
  rw [integral_sub (integrable_const _) (hx.mul_const _), integral_mul_const]
  simp [row]

theorem row_int (hq : 2 ≤ q) (hu : UnitBound u) (i j : V) (t : Path V q) :
    Integrable (row u j t) (I i t) := by
  have := prob hq i t
  have := prob hq j t
  exact (hu.integrable ((I i t).prod (I j t))).integral_prod_left

theorem R_row_int (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (s t : Path V q) :
    Integrable (fun x => (W u j τ s x - τ/2) - row u j t x * log (W u j τ s x)) (I i t) := by
  have := prob hq i t
  refine ((W_int hq hu ht hs i j s t).sub (integrable_const _)).sub
    ((row_int hq hu i j t).mul_bdd (W_meas hq hu j τ s).log.aestronglyMeasurable
      (c := -log (τ/2)) ?_)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonpos (log_nonpos (W_pos u j ht _ _).le (W_hi hq hu hs _ _ _))]
  exact neg_le_neg (log_le_log (half_pos ht) (W_lo _ _ _ _ _))

theorem J_le_R (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : J u i j τ t ≤ R u i j τ t t := by
  have := prob hq i t
  rw [R_formula hq hu ht hs, J]
  have hi := (W_int hq hu ht hs i j t t).sub (integrable_const (τ/2))
  have h : (∫ x, W u j τ t x - τ/2 ∂I i t) = (∫ x, W u j τ t x ∂I i t) - τ/2 := by
    rw [integral_sub (W_int hq hu ht hs i j t t) (integrable_const _)]
    simp
  rw [← h]
  refine integral_mono hi (R_row_int hq hu ht hs _ _ _ _) fun x => ?_
  have hnn := mul_nonpos_of_nonneg_of_nonpos (row_nonneg hu j t x)
    (log_nonpos (W_pos u j ht t x).le (W_hi hq hu hs _ _ _))
  linarith

theorem R_step (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) :
    R u i j τ (d::t) (d::t) ≤ R u i j τ t (d::t) := by
  rw [R_formula hq hu ht hs, R_formula hq hu ht hs]
  refine integral_mono (R_row_int hq hu ht hs _ _ _ _) (R_row_int hq hu ht hs _ _ _ _) ?_
  intro x
  have h := log_cost (W_pos u j ht t x) (W_mono u j τ t d x)
    (c := row u j (d::t) x) (by
      intro hx
      rw [W] at hx ⊢
      exact max_le (lt_max_iff.mp hx |>.resolve_left (lt_irrefl _) |>.le) le_rfl)
  linarith

theorem R_initial (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) :
    R u i j τ ([] : Path V q) [] ≤ (1 + log (2 / τ)) * ∫ z, u z ∂square := by
  let t : Path V q := []
  have := prob hq i t
  have := cell_probability 0 zero_lt_one
  have := prob hq j t
  have he : (∫ z, u z ∂square) = ∫ x, row u j t x ∂I i t :=
    integral_prod _ (hu.integrable ((I i t).prod (I j t)))
  rw [R_formula hq hu ht hs, he, ← integral_const_mul]
  refine integral_mono (R_row_int hq hu ht hs i j t t) ((row_int hq hu i j t).const_mul _) ?_
  intro x
  have h1 : W u j τ t x - τ/2 ≤ row u j t x := by
    unfold t
    rw [W, sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left (row_nonneg hu _ _ _))
      (le_add_of_nonneg_right (half_pos ht).le)
  have h2 := log_le_log (half_pos ht) (W_lo u j τ t x)
  rw [show (2 : ℝ) / τ = (τ/2)⁻¹ by rw [inv_div], Real.log_inv]
  change W u j τ t x - τ/2 - row u j t x * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left h2 (row_nonneg hu j t x)]

/- Oriented area law on an edge, at a single step. The proof uses
only the given endpoint marginals of the digit transition. -/
variable [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {p : Path V q → Digit V q → ℝ} {i j : V}

theorem split_pair (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j) (t : Path V q) :
    (I i t).prod (I j t) =
      ∑ d, ENNReal.ofReal (p t d) • (I i (d::t)).prod (I j (d::t)) := by
  have := prob hq i t
  have := prob hq j t
  apply Measure.prod_eq
  intro s r hs hr
  rw [Measure.finsetSum_apply]
  have H (d : Digit V q) : (I i (d::t)).prod (I j (d::t)) (s ×ˢ r) =
      I i (d::t) s * I j (d::t) r := by
    have := prob hq j (d::t)
    exact Measure.prod_prod _ _
  simp only [Measure.smul_apply, smul_eq_mul, H]
  simp only [I, base, width]
  exact cell_pair_split (D := Digit V q) hq (fun d => d i) (fun d => d j)
    (p t) (hp.nonneg t) (law_oriented G p hp i j hij t) (base t i) (base t j)
    (width_pos t hq) hs hr

theorem conditional_pair (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (t : Path V q) (f : Plane → ℝ) (hf : ∀ s : Path V q, Integrable f ((I i s).prod (I j s))) :
    (∑ d, p t d * ∫ z, f z ∂(I i (d::t)).prod (I j (d::t))) =
      ∫ z, f z ∂(I i t).prod (I j t) := by
  rw [split_pair hq hp hij t, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp.nonneg t d), smul_eq_mul]
  · exact fun d _ => (hf (d::t)).smul_measure ENNReal.ofReal_ne_top

theorem conditional_cell (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (t : Path V q) (f : ℝ → ℝ) (hf : ∀ s : Path V q, Integrable f (I i s)) :
    (∑ d, p t d * ∫ x, f x ∂I i (d::t)) = ∫ x, f x ∂I i t := by
  have h (s : Path V q) : Integrable (fun z : Plane => f z.1) ((I i s).prod (I j s)) := by
    have := prob hq j s
    exact (hf s).comp_fst _
  have he (s : Path V q) : (∫ z : Plane, f z.1 ∂(I i s).prod (I j s)) = ∫ x, f x ∂I i s := by
    have := prob hq j s
    have := prob hq i s
    rw [integral_prod _ (h s)]
    simp
  simpa only [he] using conditional_pair hq hp hij t _ h

theorem J_step (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    J u i j τ t ≤ ∑ d, p t d * J u i j τ (d::t) := by
  unfold J
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.prob, one_mul]
  rw [← conditional_cell hq hp hij t _ (W_int hq hu ht hs i j t)]
  exact sub_le_sub (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (integral_mono (W_int hq hu ht hs i j t _) (W_int hq hu ht hs i j (d::t) _)
      (W_mono _ _ _ _ d)) (hp.nonneg _ _)) le_rfl

theorem R_super (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    (∑ d, p t d * R u i j τ (d::t) (d::t)) ≤ R u i j τ t t := by
  exact (Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (R_step hq hu ht hs i j t d) (hp.nonneg t d)).trans_eq
    (conditional_pair hq hp hij t _ (R_int hq hu ht hs i j t))

end Entangled.Maximal
