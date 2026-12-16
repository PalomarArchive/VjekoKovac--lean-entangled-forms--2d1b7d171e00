module

public import Entangled.MaximalBudget

/-!
# Motion of both density numerators and of the running normalizer

The changes in the density numerators are averaged against the **child**
Lebesgue measures. The conditional expectation identity in §5 follows from
the one-digit marginals recovered from the distinguished edge law.
-/

@[expose] public noncomputable section
namespace Entangled.Maximal

open MeasureTheory Set Real
open scoped ENNReal

variable {V E : Type} {q : ℕ} {u : Plane → ℝ} {τ : ℝ}

theorem unit_norm {f : Plane → ℂ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    UnitBound (fun z => ‖f z‖) :=
  ⟨hf.norm, fun _ => norm_nonneg _, hb⟩

theorem integral_support {S : Set Plane} (hS : MeasurableSet S) (hu : UnitBound u)
    (hz : ∀ z, z ∉ S → u z = 0) : (∫ z, u z ∂square) ≤ square.real S := by
  have := cell_probability 0 zero_lt_one
  have : IsProbabilityMeasure square := by unfold square; infer_instance
  refine (integral_mono (hu.integrable square) ((integrable_const (1:ℝ)).indicator hS) ?_).trans_eq ?_
  · intro z
    by_cases h : z ∈ S
    · simpa [h] using hu.hi z
    · simp [h, hz z h]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

def change (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) : ℝ :=
  ∫ x, W u j τ (d::t) x - W u j τ t x ∂I i (d::t)

def motion (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) : ℝ :=
  (m u i j τ (d::t) - m u i j τ t) + change u i j τ t d + change (u ∘ Prod.swap) j i τ t d

theorem change_nonneg (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) :
    0 ≤ change u i j τ t d :=
  integral_nonneg fun x => sub_nonneg.mpr (W_mono _ _ _ _ _ x)

theorem motion_nonneg (u : Plane → ℝ) (i j : V) (τ : ℝ) (t : Path V q) (d : Digit V q) :
    0 ≤ motion u i j τ t d :=
  add_nonneg (add_nonneg (sub_nonneg.mpr (m_mono _ _ _ _ _ _)) (change_nonneg _ _ _ _ _ _))
    (change_nonneg _ _ _ _ _ _)

variable [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
  {p : Path V q → Digit V q → ℝ} {i j : V}

/-- The budget bound in the precise restricted-input setting of §2. -/
theorem budget_support (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    {f : Plane → ℂ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
    {S : Set Plane} (hS : MeasurableSet S) (hz : ∀ z, z ∉ S → f z = 0)
    (ht : 0 < τ) (hs : τ ≤ 1/2) (n : ℕ) :
    level p n [] (budget (fun z => ‖f z‖) i j τ) ≤ 16 * log (2 / τ)^2 * square.real S := by
  have hu := unit_norm hf hb
  exact (budget_bound hq hp hij hu ht hs n).trans (mul_le_mul_of_nonneg_left
    (integral_support hS hu fun z h => by simp [hz z h]) (by positivity))

theorem change_balance (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    (∑ d, p t d * change u i j τ t d) =
      (∑ d, p t d * J u i j τ (d::t)) - J u i j τ t := by
  have h (d : Digit V q) : change u i j τ t d =
      (∫ x, W u j τ (d::t) x ∂I i (d::t)) - ∫ x, W u j τ t x ∂I i (d::t) :=
    integral_sub (W_int hq hu ht hs i j _ _) (W_int hq hu ht hs i j _ _)
  simp only [h, J, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.prob, one_mul]
  rw [conditional_cell hq hp hij t _ (W_int hq hu ht hs i j t)]
  ring

theorem motion_balance (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1) (t : Path V q) :
    (∑ d, p t d * motion u i j τ t d) =
      (∑ d, p t d * budget u i j τ (d::t)) - budget u i j τ t := by
  simp only [motion, budget, A, mul_add, Finset.sum_add_distrib, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hp.prob, one_mul]
  rw [change_balance hq hp hij hu ht hs t, change_balance hq hp (reverse hij) hu.swap ht hs t]
  ring

/-- Uniform in the number of generations and in the choice of transition
law. In particular no contribution proportional to the depth occurs. -/
theorem motion_sum (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1/2) (n : ℕ) :
    (∑ k ∈ Finset.range n, level p k [] (fun t => ∑ d, p t d * motion u i j τ t d))
      ≤ 16 * log (2 / τ)^2 * ∫ z, u z ∂square := by
  have hs' : τ ≤ 1 := by linarith
  apply (tree_telescope hp.nonneg n _ (budget u i j τ) (fun t _ =>
    (motion_balance hq hp hij hu ht hs' t).le)).trans
  exact (sub_le_self _ (budget_nonneg hq hu ht hs' i j _)).trans (budget_bound hq hp hij hu ht hs n)

/-- The weighted telescoping step in (dyadinc). The only functional-specific
hypotheses are nonnegativity at the root and a Lipschitz bound on the motion
from frozen to actual weights at each child. The leaf term remains explicit. -/
theorem dyadic_telescope (hq : 2 ≤ q) (hp : Law G p) (hij : Joined G i j)
    (hu : UnitBound u) (ht : 0 < τ) (hs : τ ≤ 1/2) (n : ℕ)
    (F : Path V q → ℝ) (F' : Path V q → Digit V q → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F [])
    (hmotion : ∀ t, t.length < n → ∀ d,
      |m u i j τ (d::t) * F (d::t) - m u i j τ t * F' t d| ≤ C * motion u i j τ t d) :
    (∑ k ∈ Finset.range n, level p k []
      (fun t => m u i j τ t * ∑ d, p t d * (F' t d - F t))) ≤
        level p n [] (fun t => m u i j τ t * F t) +
          C * (16 * log (2 / τ)^2 * ∫ z, u z ∂square) := by
  have hs' : τ ≤ 1 := by linarith
  exact dyadic_increment hp.nonneg hp.prob n _ F _ F' _ C _ _ hC hmotion
    (fun t _ => motion_balance hq hp hij hu ht hs' t)
    (add_nonneg (mul_nonneg (ht.le.trans (m_lo _ _ _ _ _)) hF)
      (mul_nonneg hC (budget_nonneg hq hu ht hs' i j _))) le_rfl (budget_bound hq hp hij hu ht hs n)

end Entangled.Maximal
