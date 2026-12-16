module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted summation for graph forms

These results isolate the probabilistic and analytic summation arguments in
Sections 2, 5 and 6 of V. Kovač, *Entangled singular integral forms associated
with undirected graphs*. The hypotheses that require local functional estimates
and maximal-function bounds appear explicitly in the statements.
-/

noncomputable section
namespace Entangled

section Tree

variable {D : Type*} [Fintype D]

/-- Expected value of a function on descendants at depth `n` below `t`.
For the paper, `D = V → Fin q`, the root is `[]`, and the head is the newest digit.
Only the path probabilities use `p`. The measures inside each box are independent
of these transition probabilities. -/
def level (p : List D → D → ℝ) : ℕ → List D → (List D → ℝ) → ℝ
  | 0, t, f => f t
  | n + 1, t, f => ∑ d, p t d * level p n (d :: t) f

/-- Refine the bottom level instead of the top level. -/
theorem level_last (p : List D → D → ℝ) (n : ℕ) (t : List D) (f : List D → ℝ) :
    level p (n+1) t f = level p n t (fun s => ∑ d, p s d * f (d :: s)) := by
  induction n generalizing t with
  | zero => simp [level]
  | succ n ih =>
    rw [level, level]
    exact Finset.sum_congr rfl fun d _ => congrArg (p t d * ·) (ih (d :: t))

theorem level_mul (p : List D → D → ℝ) (n : ℕ) (t : List D) (c : ℝ) (f : List D → ℝ) :
    level p n t (fun s => c * f s) = c * level p n t f := by
  induction n generalizing t with
  | zero => simp [level]
  | succ n ih =>
    simp only [level, ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

theorem level_add (p : List D → D → ℝ) (n : ℕ) (t : List D) (f g : List D → ℝ) :
    level p n t (fun s => f s + g s) = level p n t f + level p n t g := by
  induction n generalizing t with
  | zero => simp [level]
  | succ n ih => simp only [level, ih, mul_add, Finset.sum_add_distrib]

theorem level_sub (p : List D → D → ℝ) (n : ℕ) (t : List D) (f g : List D → ℝ) :
    level p n t (fun s => f s - g s) = level p n t f - level p n t g := by
  induction n generalizing t with
  | zero => simp [level]
  | succ n ih => simp only [level, ih, mul_sub, Finset.sum_sub_distrib]

theorem level_mono {p : List D → D → ℝ} (hp : ∀ s d, 0 ≤ p s d)
    (n : ℕ) (t : List D) {f g : List D → ℝ}
    (h : ∀ s, s.length = n + t.length → f s ≤ g s) :
    level p n t f ≤ level p n t g := by
  induction n generalizing t with
  | zero => exact h t (by simp)
  | succ n ih =>
    rw [level, level]
    refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih (d :: t) ?_) (hp t d)
    intro s hs
    apply h s
    simp only [List.length_cons] at hs
    omega

/-- Exact probability of every prescribed projected path. For an edge take
`π d = (d i, d j)`, `A = Fin q × Fin q` and `c = 1/q²`. This remains valid
when the transition law changes after each observed digit vector. -/
theorem level_project {A : Type*} [DecidableEq A] (π : D → A)
    (p : List D → D → ℝ) (c : ℝ)
    (hlaw : ∀ s a, (∑ d, if π d = a then p s d else 0) = c)
    (w : List A) :
    level p w.length [] (fun s => if s.map π = w then 1 else 0) = c ^ w.length := by
  induction w with
  | nil => simp [level]
  | cons a w ih =>
    rw [List.length_cons, level_last]
    have h : (fun s => ∑ d, p s d * (if (d :: s).map π = a :: w then 1 else 0)) =
        (fun s => c * (if s.map π = w then 1 else 0)) := by
      funext s
      by_cases hw : s.map π = w
      · simp [hw, mul_ite, hlaw]
      · simp [hw]
    rw [h, level_mul, ih, pow_succ, mul_comm]

/-- Conditional linear terms from one column vanish after the row is revealed.
No condition on joint laws of multiple column digits is used. -/
theorem paired_centering {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (r : D → A) (i : D → B)
    (p : D → ℝ) (c : ℝ)
    (hlaw : ∀ a b, (∑ d, if (r d, i d) = (a, b) then p d else 0) = c)
    (f : A → B → ℝ) (hzero : ∀ a, ∑ b, f a b = 0) :
    ∑ d, p d * f (r d) (i d) = 0 := by
  calc
    _ = ∑ u : A × B, (∑ d, if (r d, i d) = u then p d else 0) * f u.1 u.2 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hlaw, ← Finset.mul_sum, hzero]
      simp

/-- Bellman telescoping up to the leaves of depth `N`, counting the root. -/
theorem tree_telescope {p : List D → D → ℝ} (hp : ∀ s d, 0 ≤ p s d)
    (N : ℕ) (f Ψ : List D → ℝ)
    (h : ∀ s, s.length < N → f s ≤ (∑ d, p s d * Ψ (d :: s)) - Ψ s) :
    (∑ k ∈ Finset.range N, level p k [] f) ≤ level p N [] Ψ - Ψ [] := by
  calc
    _ ≤ ∑ k ∈ Finset.range N, (level p (k+1) [] Ψ - level p k [] Ψ) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [level_last, ← level_sub]
      exact level_mono hp k [] fun s hs => h s (by simpa [hs] using Finset.mem_range.mp hk)
    _ = _ := by rw [Finset.sum_range_sub (fun k => level p k [] Ψ), level]

/-- Section 5, equation `dyadinc`, with explicit constants. `E'` is the frozen
functional after refinement, `Δ` is the increase in weights and `B` is the
budget. The bounds on the leaves give the uniform estimate by taking `N = n+1`,
`C = C₁ℓ`, `R = C₂ℓ n₀ H²`, `S = C₃ n₀ H²`. -/
theorem dyadic_increment {p : List D → D → ℝ} (hp : ∀ s d, 0 ≤ p s d)
    (hprob : ∀ s, ∑ d, p s d = 1) (N : ℕ)
    (m E B : List D → ℝ) (E' Δ : List D → D → ℝ)
    (C R S : ℝ) (hC : 0 ≤ C)
    (hmotion : ∀ s, s.length < N → ∀ d,
      |m (d :: s) * E (d :: s) - m s * E' s d| ≤ C * Δ s d)
    (hbalance : ∀ s, s.length < N →
      (∑ d, p s d * Δ s d) = (∑ d, p s d * B (d :: s)) - B s)
    (hinit : 0 ≤ m [] * E [] + C * B [])
    (hE : level p N [] (fun s => m s * E s) ≤ R)
    (hB : level p N [] B ≤ S) :
    (∑ k ∈ Finset.range N, level p k []
      (fun s => m s * ∑ d, p s d * (E' s d - E s))) ≤ R + C * S := by
  let Ψ (s : List D) := m s * E s + C * B s
  refine le_trans (tree_telescope hp N _ Ψ ?_) ?_
  · intro s hs
    calc
      _ = (∑ d, p s d * (m s * E' s d)) - m s * E s := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]
        rw [mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
      _ ≤ (∑ d, p s d * (m (d :: s) * E (d :: s) + C * Δ s d)) - m s * E s := by
        refine sub_le_sub ?_ le_rfl
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (hp s d)
        linarith only [(abs_le.mp (hmotion s hs d)).1]
      _ = _ := by
        have hmul (f : D → ℝ) : (∑ d, p s d * (C * f d)) = C * ∑ d, p s d * f d := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
        simp only [Ψ, mul_add, Finset.sum_add_distrib]
        rw [hmul (Δ s), hbalance s hs, hmul (fun d => B (d :: s))]
        ring
  · apply le_trans (sub_le_self _ hinit)
    dsimp [Ψ]
    rw [level_add, level_mul]
    exact add_le_add hE (mul_le_mul_of_nonneg_left hB hC)

end Tree

section Row

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Probability of the child `d` under a tilt of size `ε`. -/
def tilt (σ : D → ℝ) (ε : ℝ) (d : D) : ℝ :=
  (1 + ε * σ d) / (Fintype.card D : ℝ)

theorem tilt_probability (σ : D → ℝ)
    (hσ : ∀ d, |σ d| ≤ 1) (hz : ∑ d, σ d = 0)
    (ε : ℝ) (hε : |ε| ≤ 1) :
    (∀ d, 0 ≤ tilt σ ε d) ∧ (∑ d, tilt σ ε d) = 1 := by
  constructor
  · intro d
    have hu : |ε * σ d| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul hε (hσ d) (abs_nonneg _) zero_le_one
    exact div_nonneg (by linarith only [(abs_le.mp hu).1]) (Nat.cast_nonneg _)
  · have hc : (Fintype.card D : ℝ) ≠ 0 := by positivity
    simp only [tilt, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hz]
    simp [hc]

/-- Section 5, final Jensen step. The two tilted row laws jointly recover
the uniform law, even when the row child measures `x d` have unequal masses. -/
theorem tilted_row_jensen {M : Type*} [AddCommGroup M] [Module ℝ M]
    (σ : D → ℝ) (hσ : ∀ d, |σ d| ≤ 1) (hz : ∑ d, σ d = 0)
    (x : D → M) {s : Set M} (hx : ∀ d, x d ∈ s)
    (E : M → ℝ) (hE : ConvexOn ℝ s E) :
    (E (∑ d, tilt σ 1 d • x d) + E (∑ d, tilt σ (-1) d • x d)) / 2 ≤
      ∑ d, E (x d) / (Fintype.card D : ℝ) := by
  have aux (ε : ℝ) (hε : |ε| ≤ 1) :
      E (∑ d, tilt σ ε d • x d) ≤ ∑ d, tilt σ ε d * E (x d) := by
    obtain ⟨hn, hu⟩ := tilt_probability σ hσ hz ε hε
    exact hE.map_sum_le (fun d _ => hn d) hu (fun d _ => hx d)
  refine le_trans (div_le_div_of_nonneg_right
    (add_le_add (aux 1 (by simp)) (aux (-1) (by simp))) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun d _ => le_of_eq ?_
  unfold tilt
  ring

end Row

section RowSum

variable {D I M : Type*} [Fintype D] [Fintype I] [Nonempty I] {q : ℕ} [NeZero q]
variable [AddCommGroup M] [Module ℝ M]

/-- Joint edge uniformity implies uniformity of a row digit. -/
theorem row_uniform (p : D → ℝ) (r j : D → Fin q)
    (hlaw : ∀ a b, (∑ d, if (r d, j d) = (a,b) then p d else 0) = 1/(q:ℝ)^2)
    (f : Fin q → ℝ) :
    (∑ d, p d * f (r d)) = ∑ a, f a / (q:ℝ) := by
  calc
    _ = ∑ u : Fin q × Fin q, (∑ d, if (r d, j d) = u then p d else 0) * f u.1 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp [ite_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hlaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
      field_simp

/-- The probability calculation at a star. `E` evaluates the functional on
row measures, `x` lists the possible refined row measures and `F` evaluates
the full frozen refinement on each child. The column bound can depend on
the row through the entire array `L` of centered linear terms. Only
the row-column laws, never the column-column laws, enter this calculation. -/
theorem row_estimate (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (hu : ∑ d, p d = 1)
    (r : D → Fin q) (j : I → D → Fin q)
    (hlaw : ∀ i a b, (∑ d, if (r d, j i d) = (a,b) then p d else 0) = 1/(q:ℝ)^2)
    (σ : Fin q → ℝ) (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0)
    (x : Fin q → M) {s : Set M} (hx : ∀ a, x a ∈ s)
    (E : M → ℝ) (hE : ConvexOn ℝ s E)
    (L : I → Fin q → Fin q → ℝ) (hL : ∀ i a, ∑ b, L i a b = 0)
    (E₀ H : ℝ) (F loss : D → ℝ)
    (hTaylor : H ≤
      (E (∑ a, tilt σ 1 a • x a) + E (∑ a, tilt σ (-1) a • x a)) / 2 - E₀)
    (hcol : ∀ d, (∑ i, L i (r d) (j i d)) - loss d ≤ F d - E (x (r d))) :
    H ≤ (∑ d, p d * (F d - E₀)) + ∑ d, p d * loss d := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hr := row_uniform p r (j i₀) (hlaw i₀) (fun a => E (x a))
  have hj := tilted_row_jensen σ hσ hz x hx E hE
  rw [Fintype.card_fin] at hj
  have hc : (∑ d, p d * ∑ i, L i (r d) (j i d)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ =>
      paired_centering r (j i) p _ (hlaw i) (L i) (hL i)
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun d _ => mul_le_mul_of_nonneg_left (hcol d) (hp d))
  simp only [mul_sub, Finset.sum_sub_distrib] at he ⊢
  rw [← Finset.sum_mul, hu, one_mul]
  linarith only [hTaylor, hr, hj, he, hc]

/-- The budget identity for moving weights on a single parent. Here `u`
and `v` are averages of the old weights on the new coordinate intervals,
whereas `u'` and `v'` are averages of the new weights on those intervals.
The parent averages are computed with the uniform local interval law. -/
theorem budget_balance (p : D → ℝ) (hu : ∑ d, p d = 1) (r j : D → Fin q)
    (hlaw : ∀ a b, (∑ d, if (r d, j d) = (a,b) then p d else 0) = 1/(q:ℝ)^2)
    (τ m : ℝ) (u v : Fin q → ℝ) (m' u' v' : D → ℝ) :
    (∑ d, p d * ((m' d - m) + (u' d - u (r d)) + (v' d - v (j d)))) =
      (∑ d, p d * ((m' d - τ) + (u' d - τ/2) + (v' d - τ/2))) -
        ((m - τ) + ((∑ a, u a / (q:ℝ)) - τ/2) + ((∑ b, v b / (q:ℝ)) - τ/2)) := by
  have h₁ := row_uniform p r j hlaw u
  have h₂ := row_uniform p j r (fun a b => by
    simpa only [Prod.mk.injEq, and_comm] using hlaw b a) v
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h₁, h₂]
  simp only [← Finset.sum_mul, hu, one_mul]
  ring

/-- Weighted row estimate through every nonleaf level of a finite tree.
The error `T` is the weighted total of the column losses, controlled in
the paper by the separate single-edge estimates. The other three constants
are exactly those in `dyadic_increment`. -/
theorem dyadic_test {p : List D → D → ℝ} (hp : ∀ s d, 0 ≤ p s d)
    (hprob : ∀ s, ∑ d, p s d = 1) (N : ℕ)
    (r : D → Fin q) (j : I → D → Fin q)
    (hlaw : ∀ s i a b, (∑ d, if (r d, j i d) = (a,b) then p s d else 0) = 1/(q:ℝ)^2)
    (m E B H : List D → ℝ) (E' Δ loss : List D → D → ℝ)
    (C R S T : ℝ) (hC : 0 ≤ C) (hm : ∀ s, 0 ≤ m s)
    (hmotion : ∀ s, s.length < N → ∀ d,
      |m (d :: s) * E (d :: s) - m s * E' s d| ≤ C * Δ s d)
    (hbalance : ∀ s, s.length < N →
      (∑ d, p s d * Δ s d) = (∑ d, p s d * B (d :: s)) - B s)
    (hinit : 0 ≤ m [] * E [] + C * B [])
    (hE : level p N [] (fun s => m s * E s) ≤ R)
    (hB : level p N [] B ≤ S)
    (hloss : (∑ k ∈ Finset.range N, level p k []
      (fun s => m s * ∑ d, p s d * loss s d)) ≤ T)
    (σ : List D → Fin q → ℝ) (hσ : ∀ s a, |σ s a| ≤ 1) (hz : ∀ s, ∑ a, σ s a = 0)
    (x : List D → Fin q → M) (U : List D → Set M) (hx : ∀ s a, x s a ∈ U s)
    (F : List D → M → ℝ) (hF : ∀ s, ConvexOn ℝ (U s) (F s))
    (L : List D → I → Fin q → Fin q → ℝ) (hL : ∀ s i a, ∑ b, L s i a b = 0)
    (hTaylor : ∀ s, s.length < N → H s ≤
      (F s (∑ a, tilt (σ s) 1 a • x s a) + F s (∑ a, tilt (σ s) (-1) a • x s a)) / 2 - E s)
    (hcol : ∀ s, s.length < N → ∀ d,
      (∑ i, L s i (r d) (j i d)) - loss s d ≤ E' s d - F s (x s (r d))) :
    (∑ k ∈ Finset.range N, level p k [] (fun s => m s * H s)) ≤ R + C * S + T := by
  have hmain := dyadic_increment hp hprob N m E B E' Δ C R S hC hmotion hbalance hinit hE hB
  refine le_trans ?_ (add_le_add hmain hloss)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← level_add]
  refine level_mono hp k [] fun s hs => ?_
  have hsn : s.length < N := by simpa [hs] using Finset.mem_range.mp hk
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (row_estimate (p s) (hp s) (hprob s) r j (hlaw s) (σ s) (hσ s) (hz s)
      (x s) (hx s) (F s) (hF s) (L s) (hL s) (E s) (H s) (E' s) (loss s)
      (hTaylor s hsn) (hcol s hsn)) (hm s)

end RowSum

/-! ## Nontangential maximal functions in §6.1 -/

namespace Cone
open Filter Set
open scoped Topology NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-- Points in the nontangential cone above `(t,p)`. -/
def region (t : ℝ) (p : X) : Set (ℝ × X) := {z | t + dist p z.2 ≤ z.1}

/-- The maximal function at `(t,p)`, with the lower cutoff already incorporated
in `f`. The finite product norm on `ι → ℝ` is the maximum norm. -/
def envelope (f : ℝ × X → ℝ) (t : ℝ) (p : X) : ℝ := sSup (f '' region t p)

/-- Bounds for the averaged data before taking nontangential maxima.
The exponent `d` is one for either endpoint and two for the scalar weight. -/
structure Control (f : ℝ × X → ℝ) (d : ℕ) (τ B : ℝ) : Prop where
  cutoff : 0 ≤ τ
  lower : ∀ t : ℝ, 0 < t → ∀ p : X, τ ≤ f (t,p)
  upper : ∀ t : ℝ, 0 < t → ∀ p : X, f (t,p) ≤ B
  scale : ∀ t : ℝ, 0 < t → ∀ (p : X) (h : ℝ), 0 ≤ h →
    f (t,p) ≤ (1+h/t)^d * f (t+h,p)

variable {f : ℝ × X → ℝ} {d : ℕ} {τ B : ℝ} {t : ℝ}

theorem mem_region (t : ℝ) (p : X) : (t,p) ∈ region t p := by simp [region]

namespace Control

variable (hf : Control f d τ B)
include hf

theorem bounded (ht : 0 < t) (p : X) : BddAbove (f '' region t p) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨⟨r,q⟩, hr, rfl⟩
  change t + dist p q ≤ r at hr
  exact hf.upper r (by linarith [dist_nonneg (x := p) (y := q)]) q

theorem bounds (ht : 0 < t) (p : X) : τ ≤ envelope f t p ∧ envelope f t p ≤ B := by
  constructor
  · exact (hf.lower t ht p).trans (le_csSup (hf.bounded ht p) (mem_image_of_mem f (mem_region t p)))
  · refine csSup_le ⟨_, mem_image_of_mem f (mem_region t p)⟩ ?_
    rintro _ ⟨⟨r,q⟩, hr, rfl⟩
    change t + dist p q ≤ r at hr
    exact hf.upper r (by linarith [dist_nonneg (x := p) (y := q)]) q

theorem nested (ht : 0 < t) (p q : X) {s : ℝ} (hs : t + dist p q ≤ s) :
    envelope f s q ≤ envelope f t p := by
  refine csSup_le_csSup (hf.bounded ht p) ⟨_, mem_image_of_mem f (mem_region s q)⟩
    (image_mono ?_)
  rintro ⟨r,y⟩ h
  change s + dist q y ≤ r at h
  change t + dist p y ≤ r
  linarith [dist_triangle p q y]

theorem growth (ht : 0 < t) (p : X) {h : ℝ} (hh : 0 ≤ h) :
    envelope f t p ≤ (1+h/t)^d * envelope f (t+h) p := by
  refine csSup_le ⟨_, mem_image_of_mem f (mem_region t p)⟩ ?_
  rintro _ ⟨⟨r,q⟩, hr, rfl⟩
  change t + dist p q ≤ r at hr
  have htr : t ≤ r := by linarith [dist_nonneg (x := p) (y := q)]
  have hpos := ht.trans_le htr
  refine le_trans (hf.scale r hpos q h hh) (mul_le_mul ?_ ?_ ?_ (by positivity))
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_left hh ht htr) _) _
  · exact le_csSup (hf.bounded (by positivity) p)
      (mem_image_of_mem f (show (r+h,q) ∈ region (t+h) p from by
        change t+h + dist p q ≤ r+h
        linarith))
  · exact hf.cutoff.trans (hf.lower _ (by positivity) q)

/-- Uniform variation in scale. This follows by applying Bernoulli's
inequality to the inverse dilation factor `t/(t+h)`. -/
theorem scale_difference {a : ℝ} (ha : 0 < a) (ht : a ≤ t) (p : X)
    {h : ℝ} (hh : 0 ≤ h) :
    envelope f t p - envelope f (t+h) p ≤ (d:ℝ) * B / a * h := by
  have hpos := ha.trans_le ht
  have ht' : 0 < t + h := by positivity
  have hg := hf.growth hpos p hh
  have hi : (t/(t+h))^d * envelope f t p ≤ envelope f (t+h) p := by
    refine le_trans (mul_le_mul_of_nonneg_left hg (by positivity)) ?_
    rw [← mul_assoc, ← mul_pow, show t/(t+h) * (1+h/t) = 1 by field_simp, one_pow, one_mul]
  have hk := one_add_mul_sub_le_pow (by linarith [show 0 ≤ t/(t+h) by positivity] :
      -1 ≤ t/(t+h)) d
  have hn := hf.cutoff.trans (hf.bounds hpos p).1
  have hh' : 1 - t/(t+h) = h/(t+h) := by field_simp; ring
  calc
    _ ≤ (d:ℝ) * (1 - t/(t+h)) * envelope f t p := by
      linarith only [mul_le_mul_of_nonneg_right hk hn, hi]
    _ ≤ (d:ℝ) * (h/a) * B := by
      rw [hh']
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hh ha (by linarith)) (by positivity))
        (hf.bounds hpos p).2 hn (by positivity)
    _ = _ := by ring

/-- Joint Lipschitz bound, uniform on the half-space `t ≥ a > 0`. -/
theorem lipschitz {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith (2 * (d:ℝ) * B / a).toNNReal
      (fun z : ℝ × X => envelope f z.1 z.2) {z | a ≤ z.1} := by
  have hu (z w : ℝ × X) (hz : a ≤ z.1) (hw : a ≤ w.1) :
      envelope f z.1 z.2 - envelope f w.1 w.2 ≤
        ((2 * (d:ℝ) * B / a).toNNReal : ℝ) * dist z w := by
    have hm : w.1 + dist w.2 z.2 ≤ z.1 + 2 * dist z w := by
      rw [Prod.dist_eq, dist_comm w.2, Real.dist_eq]
      linarith [le_max_left |z.1-w.1| (dist z.2 w.2),
        le_max_right |z.1-w.1| (dist z.2 w.2), neg_le_abs (z.1-w.1)]
    calc
      _ ≤ envelope f z.1 z.2 - envelope f (z.1 + 2 * dist z w) z.2 :=
        sub_le_sub le_rfl (hf.nested (ha.trans_le hw) w.2 z.2 hm)
      _ ≤ (d:ℝ) * B / a * (2 * dist z w) := hf.scale_difference ha hz z.2 (by positivity)
      _ = 2 * (d:ℝ) * B / a * dist z w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hu z w hz hw, by simpa [dist_comm w z] using hu w z hw hz⟩

/-- The scale variation at one center on an arbitrary positive compact
interval is bounded by the initial excess over the cutoff. -/
theorem variation {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (p : X) :
    IntervalIntegrable (fun t => |deriv (fun s => envelope f s p) t|)
      MeasureTheory.volume a b ∧
    (∫ t in a..b, |deriv (fun s => envelope f s p) t|) ≤ envelope f a p - τ := by
  let v (s : ℝ) := envelope f s p
  have hl : LipschitzOnWith (2 * (d:ℝ) * B / a).toNNReal v (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h := (hf.lipschitz ha).dist_le_mul (x := (x,p)) (y := (y,p)) hx.1 hy.1
    simpa [v, Prod.dist_eq, dist_nonneg] using h
  have hac := hl.absolutelyContinuousOnInterval
  refine ⟨hac.intervalIntegrable_deriv.abs, ?_⟩
  have hnon (x : ℝ) (hx : x ∈ uIcc a b) : deriv v x ≤ 0 := by
    rw [uIcc_of_le hab] at hx
    by_cases h : DifferentiableAt ℝ v x
    · refine le_of_tendsto h.hasDerivAt.tendsto_slope_zero_right ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hpos : 0 < u := hu
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hf.nested (ha.trans_le hx.1) p p (by simp [hpos.le])))
    · rw [deriv_zero_of_not_differentiableAt h]
  calc
    _ = ∫ t in a..b, -deriv v t :=
      intervalIntegral.integral_congr fun t ht => abs_of_nonpos (hnon t ht)
    _ = v a - v b := by rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub, neg_sub]
    _ ≤ _ := sub_le_sub le_rfl (hf.bounds (ha.trans_le hab) p).1

end Control

/-- The two differential inequalities in §6.1 at every differentiability
point. The spatial derivatives are tested simultaneously in the sign
direction of the gradient. -/
theorem Control.differential {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ℝ × (ι → ℝ) → ℝ} (hg : Control g d τ B) (ht : 0 < t) (p : ι → ℝ)
    (A : ℝ × (ι → ℝ) →L[ℝ] ℝ)
    (hA : HasFDerivAt (fun z : ℝ × (ι → ℝ) => envelope g z.1 z.2) A (t,p)) :
    (∑ i, |A (0, Pi.single i 1)|) ≤ -A (1,0) ∧ -A (1,0) ≤ (d:ℝ) * envelope g t p / t := by
  have line (w : ι → ℝ) :
      HasDerivAt (fun u : ℝ => envelope g (t+u) (p + u • w)) (A (1,w)) 0 := by
    have hu := ((hasDerivAt_id' (0:ℝ)).smul_const ((1,w) : ℝ × (ι → ℝ))).const_add (t,p)
    simpa [Function.comp_def] using hA.comp_hasDerivAt_of_eq 0 hu (by simp)
  have tangent (w : ι → ℝ) (hw : ‖w‖ ≤ 1) : A (1,w) ≤ 0 := by
    refine le_of_tendsto (line w).tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hpos : 0 < u := hu
    simp only [zero_add, add_zero, zero_smul, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hg.nested ht p _ ?_))
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    exact add_le_add_right (mul_le_of_le_one_right hpos.le hw) _
  constructor
  · let e (i : ι) : ℝ × (ι → ℝ) := (0, Pi.single i 1)
    let w (i : ι) : ℝ := if A (e i) < 0 then -1 else 1
    have hw : ‖w‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      unfold w
      split <;> simp
    have hsum : (1,w) = ((1,0) : ℝ × (ι → ℝ)) + ∑ i, w i • e i := by
      apply Prod.ext
      · simp [e, Prod.fst_sum]
      · funext i
        simp [e, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    have hsign (i : ι) : w i * A (e i) = |A (e i)| := by
      dsimp [w]
      split
      · next h => simp [abs_of_neg h]
      · next h => simp [abs_of_nonneg (le_of_not_gt h)]
    have h := tangent w hw
    rw [hsum, map_add, map_sum] at h
    simp only [map_smul, smul_eq_mul, hsign] at h
    change (∑ i, |A (e i)|) ≤ -A (1,0)
    linarith only [h]
  · have hpow : HasDerivAt (fun u : ℝ => (1+u/t)^d) ((d:ℝ)*(1/t)) 0 := by
      convert (((hasDerivAt_id' (0:ℝ)).div_const t).const_add 1).pow d using 1
      simp
    have h := hpow.mul (line 0)
    have h' := h.tendsto_slope_zero_right
    simp only [Pi.mul_apply, zero_add, zero_div, add_zero, one_pow, one_mul, smul_zero, smul_eq_mul] at h'
    have hpos := ge_of_tendsto h' (b := 0) (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hpos : 0 < u := hu
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (hg.growth ht p hpos.le)))
    simp only [div_eq_mul_inv] at hpos ⊢
    linarith only [hpos]

end Cone
section Heat

open MeasureTheory Set

/-- Absorbing the square-root error in the center-plane calculation.
Take `c = C₀ (1+β)`, `u = ℓ e` and `q = Qᵢᵢ`. -/
theorem heat_absorb (m c u q : ℝ) (hm : 0 ≤ m) (hu : 0 ≤ u) (hq : 0 ≤ q) :
    c * m * (u + Real.sqrt (u * q)) ≤
      m * q / 2 + (c + c^2 / 2) * m * u := by
  have hh : c * (u + Real.sqrt (u * q)) ≤ q / 2 + (c + c^2 / 2) * u := by
    rw [Real.sqrt_mul hu]
    nlinarith only [sq_nonneg (Real.sqrt q - c * Real.sqrt u),
      Real.sq_sqrt hq, congrArg (fun z => c^2 * z) (Real.sq_sqrt hu)]
  linarith only [mul_le_mul_of_nonneg_left hh hm]

/-- From the a.e. differential inequality to equation `heat` in Section 6.
Here `F = ⟨mE⟩`, `Q` is the averaged Hessian expression with column cross
terms, `e = ⟨me⟩`, and `C` includes the factor `(1+β)²ℓ`. No sign of the
mixed terms or everywhere differentiability is needed. -/
theorem heat_increment {a b C R S : ℝ} (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C)
    (F Q e : ℝ → ℝ) (hF : AbsolutelyContinuousOnInterval F a b)
    (hQ : IntervalIntegrable (fun t => Q t / t) volume a b)
    (he : IntervalIntegrable (fun t => e t / t) volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), Q t ≤ -t * deriv F t + C * e t)
    (hl : F a ≤ R) (hr : 0 ≤ F b) (hv : (∫ t in a..b, e t / t) ≤ S) :
    (∫ t in a..b, Q t / t) ≤ R + C * S := by
  have hi : IntervalIntegrable (fun t => -deriv F t) volume a b := hF.intervalIntegrable_deriv.neg
  have hj := he.const_mul C
  calc
    _ ≤ ∫ t in a..b, -deriv F t + C * (e t / t) := by
      refine intervalIntegral.integral_mono_ae_restrict hab hQ (hi.add hj) ?_
      filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht ht'
      have ht₀ := lt_of_lt_of_le ha ht'.1
      refine le_trans (div_le_div_of_nonneg_right ht ht₀.le) (le_of_eq ?_)
      change (-t * deriv F t + C * e t) / t = -deriv F t + C * (e t / t)
      field_simp
    _ ≤ R + C * S := by
      rw [intervalIntegral.integral_add hi hj]
      simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        hF.integral_deriv_eq_sub]
      exact add_le_add (by linarith only [hl, hr]) (mul_le_mul_of_nonneg_left hv hC)

end Heat

section Tails

open MeasureTheory Set

/-- Exact geometric sum of the coefficients in the frequency partition. -/
theorem frequency_cost : HasSum (fun j : ℕ => ((1 : ℝ) / 2)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) using 1
  norm_num

/-- Quantitative version of the final shift-variance integral in Section 6.
Integrability is part of the conclusion, independently of Lean's convention
for the value of an integral when the integrand is not integrable. -/
theorem variance_cost (A C : ℝ) (hC : 0 ≤ C) (hA : C < A) :
    IntegrableOn (fun β : ℝ => β ^ (-A) * (1+β)^C / β) (Ioi 1) ∧
    (∫ β : ℝ in Ioi 1, β ^ (-A) * (1+β)^C / β) ≤ (2:ℝ)^C / (A-C) := by
  have hk : C - A - 1 < -1 := by linarith
  have hi : IntegrableOn (fun β : ℝ => (2:ℝ)^C * β^(C - A - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hk zero_lt_one).const_mul _
  have bound : ∀ β : ℝ, 1 < β →
      β ^ (-A) * (1+β)^C / β ≤ (2:ℝ)^C * β^(C - A - 1) := by
    intro β hβ
    have hp : 0 < β := zero_lt_one.trans hβ
    calc
      _ ≤ β ^ (-A) * (2*β)^C / β := by
        have h := Real.rpow_le_rpow (by positivity : 0 ≤ 1+β)
          (by linarith : 1+β ≤ 2*β) hC
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hp.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, Real.rpow_sub_one hp.ne',
          sub_eq_add_neg C A, Real.rpow_add hp]
        ring
  have hI : IntegrableOn (fun β : ℝ => β ^ (-A) * (1+β)^C / β) (Ioi 1) := by
    refine hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
    have hp : 0 < β := zero_lt_one.trans hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact bound β hβ
  refine ⟨hI, (integral_mono_ae hI hi ?_).trans (le_of_eq ?_)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with β hβ
    exact bound β hβ
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt hk zero_lt_one, Real.one_rpow]
    rw [show C-A-1+1 = -(A-C) by ring, neg_div_neg_eq, mul_one_div]

end Tails

end Entangled
