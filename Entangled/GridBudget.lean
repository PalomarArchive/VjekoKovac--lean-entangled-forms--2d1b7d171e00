module

public import Entangled.GridSchur

/-!
# Finite weight budget and motion

Both estimates use the original finite support cardinality. The motion
is computed on the refined marginals of the child. In particular these
formulas apply to paths with zero transition probability.
-/

@[expose] public noncomputable section
namespace Entangled.Grid

open MeasureTheory Real

variable {V E : Type} {q m : ℕ} [Fintype E]
    (G : Graph V E) (e : E) (U : E → Fin (m+1) × Fin (m+1) → ℂ) {τ : ℝ}

def budget (τ : ℝ) (t : Path V q) : ℝ :=
  normalizer G e U τ t - τ +
    (∑ x, ν m t (G.left e) x * (wa G e U τ t x - τ/2)) +
    (∑ y, ν m t (G.right e) y * (wb G e U τ t y - τ/2))

def motion (τ : ℝ) (t : Path V q) (d : Digit V q) : ℝ :=
  normalizer G e U τ (d::t) - normalizer G e U τ t +
    (∑ x, ν m (d::t) (G.left e) x * (wa G e U τ (d::t) x - wa G e U τ t x)) +
    (∑ y, ν m (d::t) (G.right e) y * (wb G e U τ (d::t) y - wb G e U τ t y))

theorem budget_eq (hq : 2 ≤ q) (τ : ℝ) (t : Path V q) :
    budget G e U τ t = Maximal.budget (kernel U e) (G.left e) (G.right e) τ t := by
  simp only [budget, normalizer, wa, wb, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ν_sum hq, one_mul]
  rw [W_integral hq (kernel_left e U), W_integral hq (kernel_right e U)]
  simp only [Maximal.budget, Maximal.A, Maximal.J, add_assoc]

theorem motion_eq (hq : 2 ≤ q) (ht : 0 < τ) (hs : τ ≤ 1) (hU : ∀ z, ‖U e z‖ ≤ 1)
    (t : Path V q) (d : Digit V q) :
    motion G e U τ t d = Maximal.motion (kernel U e) (G.left e) (G.right e) τ t d := by
  have hu := kernel_unit e U hU
  simp only [motion, normalizer, wa, wb, mul_sub, Finset.sum_sub_distrib]
  simp only [W_integral hq (kernel_left e U), W_integral hq (kernel_right e U),
    Maximal.motion, Maximal.change]
  rw [integral_sub (Maximal.W_int hq hu ht hs _ _ _ _) (Maximal.W_int hq hu ht hs _ _ _ _),
      integral_sub (Maximal.W_int hq hu.swap ht hs _ _ _ _) (Maximal.W_int hq hu.swap ht hs _ _ _ _)]

omit [Fintype E] in
theorem kernel_support (hU : ∀ z, ‖U e z‖ ≤ 1)
    {T : Finset (Fin (m+1) × Fin (m+1))} (hz : ∀ z, z ∉ T → U e z = 0) :
    (∫ z, kernel U e z ∂square) ≤ T.card * (((m:ℝ)+1)⁻¹ ^ 2) := by
  have := cell_probability 0 zero_lt_one
  have : IsProbabilityMeasure square := by unfold square; infer_instance
  let f (z : Fin (m+1) × Fin (m+1)) := ‖U e z‖
  have hi : Integrable f (square.map (project m)) := Integrable.of_finite
  change (∫ z, f (project m z) ∂square) ≤ _
  rw [← integral_map (project_measurable m).aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype hi]
  simp only [project_mass, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [f, hz x hx])]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (((m:ℝ)+1)⁻¹ ^ 2))
    fun x _ => mul_le_of_le_one_right (sq_nonneg _) (hU x)) ?_
  rw [Finset.sum_const, nsmul_eq_mul]

variable [Fintype V] [DecidableEq V] {p : Path V q → Digit V q → ℝ}

theorem motion_balance (hq : 2 ≤ q) (hp : Law G p) (ht : 0 < τ) (hs : τ ≤ 1)
    (hU : ∀ z, ‖U e z‖ ≤ 1) (t : Path V q) :
    (∑ d, p t d * motion G e U τ t d) =
      (∑ d, p t d * budget G e U τ (d::t)) - budget G e U τ t := by
  simp only [motion_eq G e U hq ht hs hU, budget_eq G e U hq]
  exact Maximal.motion_balance hq hp ⟨e, rfl⟩ (kernel_unit e U hU) ht hs t

theorem budget_level (hq : 2 ≤ q) (hp : Law G p) (ht : 0 < τ) (hs : τ ≤ 1/2)
    (hU : ∀ z, ‖U e z‖ ≤ 1) {T : Finset (Fin (m+1) × Fin (m+1))}
    (hz : ∀ z, z ∉ T → U e z = 0) (n : ℕ) :
    level p n [] (budget G e U τ) ≤ 16 * log (2 / τ)^2 * (T.card * (((m:ℝ)+1)⁻¹ ^ 2)) := by
  rw [show budget G e U τ = Maximal.budget (kernel U e) (G.left e) (G.right e) τ from
    funext (budget_eq G e U hq τ)]
  exact (Maximal.budget_bound hq hp ⟨e,rfl⟩ (kernel_unit e U hU) ht hs n).trans
    (mul_le_mul_of_nonneg_left (kernel_support e U hU hz) (by positivity))

theorem motion_sum (hq : 2 ≤ q) (hp : Law G p) (ht : 0 < τ) (hs : τ ≤ 1/2)
    (hU : ∀ z, ‖U e z‖ ≤ 1) {T : Finset (Fin (m+1) × Fin (m+1))}
    (hz : ∀ z, z ∉ T → U e z = 0) (n : ℕ) :
    (∑ k ∈ Finset.range n, level p k [] (fun t => ∑ d, p t d * motion G e U τ t d))
      ≤ 16 * log (2 / τ)^2 * (T.card * (((m:ℝ)+1)⁻¹ ^ 2)) := by
  simp only [motion_eq G e U hq ht (show τ ≤ 1 by linarith) hU]
  exact (Maximal.motion_sum hq hp ⟨e,rfl⟩ (kernel_unit e U hU) ht hs n).trans
    (mul_le_mul_of_nonneg_left (kernel_support e U hU hz) (by positivity))

end Entangled.Grid
