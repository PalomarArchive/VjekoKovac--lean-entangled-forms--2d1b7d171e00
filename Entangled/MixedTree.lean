module

public import Entangled.MixedTwo

/-!
# Weighted sums of row Hessians

At each nonleaf there are two stages. The frozen child includes the
change of row and column densities, and the next node has the updated
weights. The bounds below retain explicit hypotheses on the motion and
leaf budgets. There is no assumption on the unknown row-Hessian sum or
the column costs.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E I J Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq E] [Fintype Ω] {q : ℕ} [NeZero q]

omit [DecidableEq J] in
theorem potential_bounds {δ : ℝ} (hd : 0 < δ) (A : Matrix I J ℝ) :
    0 ≤ potential δ A ∧ potential δ A ≤ logSize δ A * energy A := by
  constructor
  · apply sum_nonneg
    intro i _
    have hh := gap_nonneg hd (le_refl 0) (spectrum_nonneg A i)
    simpa [gap, phi] using hh
  · conv_rhs => rhs; rw [← spectrum_energy A]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    have he := spectrum_nonneg A i
    have hh := Real.log_le_sub_one_of_pos
      (show 0 < 1 + spectrumOf A i / δ from by positivity)
    rw [add_sub_cancel_left, le_div_iff₀ hd] at hh
    have hx := mul_le_mul_of_nonneg_right (spectralLog_le hd A i) he
    unfold spectralLog at hx
    unfold phi
    linarith

/-- Summation with an explicit motion term. At frozen weights the
increment estimate is obtained below from the matrix inequalities. -/
theorem sum_increment {p : List Ω → Ω → ℝ} (hp : ∀ u a, 0 ≤ p u a)
    (ht : ∀ u, ∑ a, p u a = 1) (N : ℕ)
    (m E B H : List Ω → ℝ) (E' Δ : List Ω → Ω → ℝ)
    (C R S : ℝ) (hC : 0 ≤ C) (hm : ∀ u, 0 ≤ m u)
    (hstep : ∀ u, u.length < N → H u ≤ 8 * ((∑ a, p u a * E' u a) - E u))
    (hmotion : ∀ u, u.length < N → ∀ a,
      |m (a :: u) * E (a :: u) - m u * E' u a| ≤ C * Δ u a)
    (hbalance : ∀ u, u.length < N →
      (∑ a, p u a * Δ u a) = (∑ a, p u a * B (a :: u)) - B u)
    (hinit : 0 ≤ m [] * E [] + C * B [])
    (hE : level p N [] (fun u => m u * E u) ≤ R)
    (hB : level p N [] B ≤ S) :
    (∑ n ∈ range N, level p n [] (fun u => m u * H u)) ≤ 8 * (R + C * S) := by
  have hh := dyadic_increment hp ht N m E B E' Δ C R S hC hmotion hbalance hinit hE hB
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 8))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  rw [← level_mul]
  apply level_mono hp
  intro u hu
  have hlen : u.length < N := by simpa [hu] using mem_range.mp hn
  rw [mul_left_comm 8]
  simp only [mul_sub (p u _), Finset.sum_sub_distrib, ← Finset.sum_mul, ht, one_mul]
  exact mul_le_mul_of_nonneg_left (hstep u hlen) (hm u)

/-- Finite tree data. Directions, normalized rows and inputs are allowed
to vary from box to box. The probability law need only be uniform on
each incident pair of digits. -/
structure Forest (I J E Ω : Type*) [Fintype Ω] (q : ℕ) where
  p : List Ω → Ω → ℝ
  r : List Ω → I → ℝ
  F : List Ω → E → Matrix I J ℝ
  u : Ω → Fin q
  v : E → Ω → Fin q
  x : List Ω → I → Fin q
  y : List Ω → E → J → Fin q
  σ : List Ω → Fin q → ℝ
  hp : ∀ t a, 0 ≤ p t a
  ht : ∀ t, ∑ a, p t a = 1
  law : ∀ t e a b, (∑ ω, if (u ω, v e ω) = (a,b) then p t ω else 0) = 1/(q : ℝ)^2
  hr : ∀ t i, 0 < r t i
  hσ : ∀ t a, |σ t a| ≤ 1
  hz : ∀ t, ∑ a, σ t a = 0

namespace Forest

variable (b : Forest I J E Ω q)

def child (t : List Ω) (a : Ω) :=
  frozen (b.F t) (b.x t) (b.y t) b.u b.v a

def oneValue (δ Λ : ℝ) (s : Finset E) (t : List Ω) :=
  augmented δ Λ q (b.r t) (b.F t) s

def oneFrozen (δ Λ : ℝ) (s : Finset E) (t : List Ω) (a : Ω) :=
  augmented δ Λ q (larger q (b.r t)) (b.child t a) s

def twoValue (δ Λ : ℝ) (s l : Finset E) (t : List Ω) :=
  augmentedTwo δ Λ q (b.r t) (b.F t) s l

def twoFrozen (δ Λ : ℝ) (s l : Finset E) (t : List Ω) (a : Ω) :=
  augmentedTwo δ Λ q (larger q (b.r t)) (b.child t a) s l

def direction (t : List Ω) := diagonal (fun i => b.σ t (b.x t i))

theorem sum_one (N : ℕ) {δ Λ : ℝ} (hd : 0 < δ) (hΛ : 0 ≤ Λ)
    {s : Finset E} (hs : s.Nonempty)
    (hf : ∀ t : List Ω, t.length < N → ∀ e i, rowSq (b.F t e) i ≤ b.r t i ^ 2)
    (hl : ∀ t : List Ω, t.length < N →
      1 + Real.log (1 + q * energy (block (b.r t) (b.F t) s) / δ) ≤ Λ)
    (m B : List Ω → ℝ) (Δ : List Ω → Ω → ℝ)
    (C R S : ℝ) (hC : 0 ≤ C) (hm : ∀ u, 0 ≤ m u)
    (hmotion : ∀ t, t.length < N → ∀ a,
      |m (a :: t) * b.oneValue δ Λ s (a :: t) - m t * b.oneFrozen δ Λ s t a| ≤ C * Δ t a)
    (hbalance : ∀ t, t.length < N →
      (∑ a, b.p t a * Δ t a) = (∑ a, b.p t a * B (a :: t)) - B t)
    (hinit : 0 ≤ B [])
    (hE : level b.p N [] (fun t => m t * b.oneValue δ Λ s t) ≤ R)
    (hB : level b.p N [] B ≤ S) :
    (∑ n ∈ range N, level b.p n [] (fun t =>
      m t * rowHessian δ (block (b.r t) (b.F t) s) (b.direction t))) ≤ 8 * (R + C * S) := by
  apply sum_increment b.hp b.ht N m (b.oneValue δ Λ s) B _
    (b.oneFrozen δ Λ s) Δ C R S hC hm _ hmotion hbalance _ hE hB
  · intro t ht
    exact frozen_step (b.hr t) hs (fun e _ => hf t ht e) hd hΛ (b.hp t) (b.ht t)
      (fun e _ => b.law t e) (b.x t) (b.y t) (b.σ t) (b.hσ t) (b.hz t) (hl t ht)
  · apply add_nonneg _ (mul_nonneg hC hinit)
    apply mul_nonneg (hm [])
    apply add_nonneg (potential_bounds hd _).1
    exact mul_nonneg (by unfold columnConstant; positivity)
      (sum_nonneg fun _ _ => (potential_bounds hd _).1)

theorem sum_two (N : ℕ) {δ Λ : ℝ} (hd : 0 < δ) (hΛ : 0 ≤ Λ)
    {s l : Finset E} (hs : s.Nonempty) (ht : l.Nonempty)
    (hf : ∀ t : List Ω, t.length < N → ∀ e i, rowSq (b.F t e) i ≤ b.r t i ^ 2)
    (hl : ∀ t : List Ω, t.length < N →
      1 + Real.log (1 + q * energy (twoBlocks (b.r t) (b.F t) s l) / δ) ≤ Λ)
    (m B : List Ω → ℝ) (Δ : List Ω → Ω → ℝ)
    (C R S : ℝ) (hC : 0 ≤ C) (hm : ∀ u, 0 ≤ m u)
    (hmotion : ∀ t, t.length < N → ∀ a,
      |m (a :: t) * b.twoValue δ Λ s l (a :: t) - m t * b.twoFrozen δ Λ s l t a| ≤ C * Δ t a)
    (hbalance : ∀ t, t.length < N →
      (∑ a, b.p t a * Δ t a) = (∑ a, b.p t a * B (a :: t)) - B t)
    (hinit : 0 ≤ B [])
    (hE : level b.p N [] (fun t => m t * b.twoValue δ Λ s l t) ≤ R)
    (hB : level b.p N [] B ≤ S) :
    (∑ n ∈ range N, level b.p n [] (fun t =>
      m t * rowHessian δ (twoBlocks (b.r t) (b.F t) s l) (b.direction t))) ≤
      8 * (R + C * S) := by
  apply sum_increment b.hp b.ht N m (b.twoValue δ Λ s l) B _
    (b.twoFrozen δ Λ s l) Δ C R S hC hm _ hmotion hbalance _ hE hB
  · intro t hn
    exact frozen_step_two (b.hr t) hs ht (hf t hn) hd hΛ (b.hp t) (b.ht t)
      (b.law t) (b.x t) (b.y t) (b.σ t) (b.hσ t) (b.hz t) (hl t hn)
  · apply add_nonneg _ (mul_nonneg hC hinit)
    apply mul_nonneg (hm [])
    refine add_nonneg (add_nonneg (potential_bounds hd _).1 ?_) ?_
    all_goals
      exact mul_nonneg (by unfold columnConstant; positivity)
        (sum_nonneg fun _ _ => (potential_bounds hd _).1)

end Forest
end Entangled.Spectral
