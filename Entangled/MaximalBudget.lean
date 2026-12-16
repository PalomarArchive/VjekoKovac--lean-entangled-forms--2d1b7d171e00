module

public import Entangled.Maximal

/-!
# Exact dyadic change-of-measure budget

For the two numerators on the distinguished edge we have an increasing
expected excess A and a decreasing expected majorant D. The second maximum
m can only rise where 2A ≥ m. Consequently
`m − τ + 2(log τ − log m) A` is a supermartingale, and adding
`(1 − 2 log τ) D` makes it a majorant of the entire budget.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real
open scoped ENNReal

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ : ℝ}

/-- The sum of both row excesses. -/
def A (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  J u i j τ t + J (u ∘ Prod.swap) j i τ t

/-- The two row potentials. -/
def D (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  R u i j τ t t + R (u ∘ Prod.swap) j i τ t t

/-- The larger of the two cell averages of the density numerators. -/
def localMax (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  max (J u i j τ t + τ/2) (J (u ∘ Prod.swap) j i τ t + τ/2)

/-- The running normalizer in Section 5, with a larger cutoff than W. -/
def m (u : Plane → ℝ) (i j : V) (τ : ℝ) : Path V q → ℝ
  | [] => max τ (localMax u i j τ ([] : Path V q))
  | d :: t => max (m u i j τ t) (localMax u i j τ (d::t))

def budget (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  m u i j τ t - τ + A u i j τ t

/-- The total potential, including both first-stage compensators. -/
def potential (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : ℝ :=
  m u i j τ t - τ + 2 * (log τ - log (m u i j τ t)) * A u i j τ t +
    (1 - 2 * log τ) * D u i j τ t

theorem reverse [Fintype E] {G : Graph V E} {i j : V} (h : Joined G i j) :
    Joined G j i := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,(Set.pair_comm _ _).trans he⟩

theorem A_nonneg (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : 0 ≤ A u i j τ t :=
  add_nonneg (J_nonneg hq hu ht hs i j t) (J_nonneg hq hu.swap ht hs j i t)

theorem A_le_D (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : A u i j τ t ≤ D u i j τ t :=
  add_le_add (J_le_R hq hu ht hs i j t) (J_le_R hq hu.swap ht hs j i t)

theorem D_initial (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) :
    D u i j τ ([] : Path V q) ≤ 2 * (1 + log (2 / τ)) * ∫ z, u z ∂square := by
  have ha := R_initial hq hu ht hs i j
  have hb := R_initial hq hu.swap ht hs j i
  have := cell_probability 0 zero_lt_one
  have h : (∫ z, (u ∘ Prod.swap) z ∂square) = ∫ z, u z ∂square := integral_prod_swap u
  rw [h] at hb
  unfold D
  linarith

theorem m_mono (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) :
    m u i j τ t ≤ m u i j τ (d::t) := by
  rw [m]; exact le_max_left _ _

theorem m_lo (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) : τ ≤ m u i j τ t := by
  induction t with
  | nil => rw [m]; exact le_max_left _ _
  | cons d t ih => exact ih.trans (m_mono _ _ _ _ _ d)

theorem m_hi (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : m u i j τ t ≤ 1 := by
  have h (s : Path V q) : localMax u i j τ s ≤ 1 :=
    max_le (J_upper hq hu ht hs _ _ _) (J_upper hq hu.swap ht hs _ _ _)
  induction t with
  | nil => rw [m]; exact max_le hs (h _)
  | cons d t ih => rw [m]; exact max_le ih (h _)

theorem m_dom (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) :
    localMax u i j τ t ≤ m u i j τ t := by
  cases t <;> rw [m] <;> exact le_max_right _ _

theorem W_mean_le_m (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) :
    (∫ x, W u j τ t x ∂I i t) ≤ m u i j τ t := by
  have h := (le_max_left _ _).trans (m_dom u i j τ t)
  simpa only [J, sub_add_cancel] using h

theorem W_swap_mean_le_m (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) :
    (∫ x, W (u ∘ Prod.swap) i τ t x ∂I j t) ≤ m u i j τ t := by
  have h := (le_max_right _ _).trans (m_dom u i j τ t)
  simpa only [J, sub_add_cancel] using h

theorem localMax_le (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : localMax u i j τ t ≤ A u i j τ t + τ/2 := by
  have ha := J_nonneg hq hu ht hs i j t
  have hb := J_nonneg hq hu.swap ht hs j i t
  unfold A localMax
  exact max_le (by linarith) (by linarith)

/-- The ratio of the two cutoffs is essential for the factor 2. -/
theorem m_cost (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) (d : Digit V q) :
    m u i j τ (d::t) - m u i j τ t ≤
      2 * A u i j τ (d::t) * (log (m u i j τ (d::t)) - log (m u i j τ t)) := by
  have hl := m_lo u i j τ t
  refine log_cost (ht.trans_le hl) (m_mono _ _ _ _ _ _) ?_
  intro h
  rw [m] at h ⊢
  have hh := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [max_eq_right hh.le]
  linarith [localMax_le hq hu ht hs i j (d::t)]

theorem budget_nonneg (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : 0 ≤ budget u i j τ t :=
  add_nonneg (sub_nonneg.mpr (m_lo _ _ _ _ _)) (A_nonneg hq hu ht hs i j t)

theorem budget_le_potential (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) (t : Path V q) : budget u i j τ t ≤ potential u i j τ t := by
  have hl := log_nonpos ht.le hs
  have hm := log_nonpos (ht.trans_le (m_lo u i j τ t)).le (m_hi hq hu ht hs i j t)
  have hc : 0 ≤ 1 - 2 * log τ := by linarith
  unfold budget potential
  linarith only [mul_le_mul_of_nonneg_left (A_le_D hq hu ht hs i j t) hc,
    mul_nonpos_of_nonpos_of_nonneg hm (A_nonneg hq hu ht hs i j t)]

theorem potential_initial (hq : 2 ≤ q) (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1)
    (i j : V) :
    potential u i j τ ([] : Path V q) ≤ 4 * (1 + log (2 / τ))^2 * ∫ z, u z ∂square := by
  let t : Path V q := []
  have hA := A_nonneg hq hu ht hs i j t
  have hD := A_le_D hq hu ht hs i j t
  have hlog := log_le_log ht (m_lo u i j τ t)
  have h₀ : m u i j τ t - τ ≤ A u i j τ t := by
    have hh := localMax_le hq hu ht hs i j t
    rw [show m u i j τ t = max τ (localMax u i j τ t) from rfl, sub_le_iff_le_add]
    exact max_le (le_add_of_nonneg_left hA) (by linarith)
  have hh : -log τ ≤ log (2/τ) := by
    rw [Real.log_div (by norm_num) ht.ne']
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
  have he := log_nonpos ht.le hs
  calc
    _ ≤ 2 * (1 + log (2 / τ)) * D u i j τ t := by
      change potential u i j τ t ≤ _
      unfold potential
      linarith only [h₀,hD,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) hA,
        mul_le_mul_of_nonneg_right hh (hA.trans hD)]
    _ ≤ 2 * (1 + log (2 / τ)) * (2 * (1 + log (2 / τ)) * ∫ z, u z ∂square) :=
      mul_le_mul_of_nonneg_left (D_initial hq hu ht hs i j) (by linarith)
    _ = _ := by ring

theorem H_ge_one (ht : 0 < τ) (hs : τ ≤ 1 / 2) : 1 ≤ log (2 / τ) := by
  have ha := log_le_sub_one_of_pos (show (0:ℝ) < 1 / 2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at ha
  have hb := log_le_log ht hs
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hb
  rw [Real.log_div (by norm_num) ht.ne']
  linarith

theorem expect_le_initial {α : Type*} [Fintype α] (w : List α → α → ℝ)
    (hw : ∀ t d, 0 ≤ w t d) (f : List α → ℝ)
    (hf : ∀ t, (∑ d, w t d * f (d::t)) ≤ f t) (n : ℕ) :
    level w n [] f ≤ f [] := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [level_last]
    exact (level_mono hw n [] fun t _ => hf t).trans ih

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {p : Path V q → Digit V q → ℝ} {i j : V}

theorem A_step (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    A u i j τ t ≤ ∑ d, p t d * A u i j τ (d::t) := by
  simp only [A, mul_add, Finset.sum_add_distrib]
  exact add_le_add (J_step hq hp hij hu ht hs t) (J_step hq hp (reverse hij) hu.swap ht hs t)

theorem D_step (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    (∑ d, p t d * D u i j τ (d::t)) ≤ D u i j τ t := by
  simp only [D, mul_add, Finset.sum_add_distrib]
  exact add_le_add (R_super hq hp hij hu ht hs t) (R_super hq hp (reverse hij) hu.swap ht hs t)

theorem potential_step (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    (∑ d, p t d * potential u i j τ (d::t)) ≤ potential u i j τ t := by
  have hc : 2 * (log τ - log (m u i j τ t)) ≤ 0 := by
    linarith [log_le_log ht (m_lo u i j τ t)]
  have he : 0 ≤ 1 - 2 * log τ := by linarith [log_nonpos ht.le hs]
  calc
    _ ≤ ∑ d, p t d * (m u i j τ t - τ + 2 * (log τ - log (m u i j τ t)) *
        A u i j τ (d::t) + (1 - 2 * log τ) * D u i j τ (d::t)) := by
      refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg _ _)
      unfold potential
      linarith only [m_cost hq hu ht hs i j t d]
    _ = m u i j τ t - τ + 2 * (log τ - log (m u i j τ t)) *
        (∑ d, p t d * A u i j τ (d::t)) + (1 - 2 * log τ) *
        ∑ d, p t d * D u i j τ (d::t) := by
      have hw (c : ℝ) (f : Digit V q → ℝ) :
          (∑ d, p t d * (c * f d)) = c * ∑ d, p t d * f d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.prob, one_mul]
      rw [hw _ (fun d => A u i j τ (d::t)), hw _ (fun d => D u i j τ (d::t))]
    _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left
        (A_step hq hp hij hu ht hs t) hc))
      (mul_le_mul_of_nonneg_left (D_step hq hp hij hu ht hs t) he)

/-- Equation (budget), including the leaves. The right side uses the actual
integral of the nonnegative input, so it remains valid with any upper
bound on that integral, in particular the measure of its support. -/
theorem budget_bound (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1/2) (n : ℕ) :
    level p n [] (budget u i j τ) ≤ 16 * log (2 / τ)^2 * ∫ z, u z ∂square := by
  have hs' : τ ≤ 1 := by linarith
  calc
    _ ≤ level p n [] (potential u i j τ) :=
      level_mono hp.nonneg n [] fun s _ => budget_le_potential hq hu ht hs' _ _ s
    _ ≤ potential u i j τ ([] : Path V q) := expect_le_initial _ hp.nonneg _
      (potential_step hq hp hij hu ht hs') n
    _ ≤ 4 * (1 + log (2 / τ))^2 * ∫ z, u z ∂square := potential_initial hq hu ht hs' i j
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg hu.lo)
      have hh := H_ge_one ht hs
      nlinarith [sq_nonneg (log (2 / τ) - 1)]

end Entangled.Maximal
