module

public import Entangled.AtomSplit

/-!
# Two nonadjacent selected vertices on finite cells

All incident edges at a selected vertex are grouped before taking
absolute values. This retains cancellation on each star. The absolute
product on the remaining edges permits one exceptional kernel of
arbitrary size. Extra copies of two coordinates in the outer sum are
dummy variables with normalized counting measure.
-/

@[expose] public noncomputable section
namespace Entangled.Atom
open Finset Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → ℂ) (F : E → D × D → ℂ)

def meets (r : V) (e : E) : Prop := G.left e = r ∨ G.right e = r

instance (r : V) (e : E) : Decidable (meets G r e) := by unfold meets; infer_instance

def val (x : V → D) (e : E) : ℂ := F e (x (G.left e), x (G.right e))

def line (r : V) (x : V → D) (a : D) : ℂ :=
  ((μ r a : ℂ) * σ r a) * ∏ e, if meets G r e then val G F (update x r a) e else 1

def star (r : V) (x : V → D) : ℂ := ∑ a, line G μ σ F r x a

def other (r s : V) (x : V → D) : ℂ :=
  (∏ i, if i = r ∨ i = s then (1:ℂ) else (μ i (x i) : ℂ) * σ i (x i)) *
    ∏ e, if meets G r e ∨ meets G s e then 1 else val G F x e

omit [Fintype V] [DecidableEq V] in
theorem exclusive {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s) (e : E)
    (hr : meets G r e) (hs : meets G s e) : False := by
  apply h
  use e
  rcases hr with a|a <;> rcases hs with b|b
  · exact False.elim (hne (a.symm.trans b))
  · rw [a,b]
  · rw [a,b, Set.pair_comm]
  · exact False.elim (hne (a.symm.trans b))

omit [Fintype V] [Fintype D] in
theorem val_away (x : V → D) (r : V) (a : D) (e : E) (h : ¬ meets G r e) :
    val G F (update x r a) e = val G F x e := by
  rw [val, update_of_ne (show G.left e ≠ r from fun he => h (.inl he)),
    update_of_ne (show G.right e ≠ r from fun he => h (.inr he))]
  rfl

omit [Fintype D] in
private theorem vertex_factor {r s : V} (h : r ≠ s) (x : V → D) (a b : D) :
    (∏ i, (μ i (update (update x r a) s b i) : ℂ) * σ i (update (update x r a) s b i)) =
    ((μ r a : ℂ) * σ r a) * ((μ s b : ℂ) * σ s b) *
      ∏ i, if i = r ∨ i = s then (1:ℂ) else (μ i (x i) : ℂ) * σ i (x i) := by
  have he (j : V) (c : ℂ) : c = ∏ i : V, if i = j then c else 1 := by simp
  rw [he r ((μ r a : ℂ) * σ r a), he s ((μ s b : ℂ) * σ s b),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hr : i = r
  · subst i; simp [h]
  by_cases hs : i = s
  · subst i; simp [h.symm]
  simp [hr,hs]

omit [Fintype D] [Fintype V] in
private theorem edge_factor {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s)
    (x : V → D) (a b : D) :
    (∏ e, val G F (update (update x r a) s b) e) =
    (∏ e, if meets G r e then val G F (update x r a) e else 1) *
    (∏ e, if meets G s e then val G F (update x s b) e else 1) *
    ∏ e, if meets G r e ∨ meets G s e then 1 else val G F x e := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases hr : meets G r e
  · have hs : ¬ meets G s e := exclusive G hne h e hr
    simp [hr,hs,val_away G F _ s _ e hs]
  by_cases hs : meets G s e
  · rw [update_comm hne]
    simp [hr,hs,val_away G F _ r _ e hr]
  simp [hr,hs,val_away G F _ s _ e hs,val_away G F _ r _ e hr]

theorem factor [Nonempty D] {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s) :
    total G μ σ F = (Fintype.card D : ℂ)⁻¹ ^ 2 *
      ∑ x, other G μ σ F r s x * star G μ σ F r x * star G μ σ F s x := by
  unfold total
  rw [split_two r s hne]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => ?_)
  rw [star, star, Finset.mul_sum _ _ (other G μ σ F r s x), Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [vertex_factor μ σ hne x a b]
  have hf := edge_factor G F hne h x a b
  unfold val at hf
  rw [hf]
  unfold other line val
  ac_rfl

/-- Only the distinguished edge's absolute value can exceed one. -/
def outside (r s : V) (e : E) (x : V → D) : ℝ :=
  (∏ i, if i = r ∨ i = s then 1 else μ i (x i)) *
    if meets G r e ∨ meets G s e then 1 else ‖val G F x e‖

omit [Fintype D] in
theorem other_le (hμ : ∀ i a, 0 ≤ μ i a) (hσ : ∀ i a, ‖σ i a‖ ≤ 1) (r s : V)
    (e : E) (hF : ∀ f, f ≠ e → ∀ a, ‖F f a‖ ≤ 1) (x : V → D) :
    ‖other G μ σ F r s x‖ ≤ outside G μ F r s e x := by
  classical
  rw [other, norm_mul, outside]
  apply mul_le_mul _ _ (norm_nonneg _) (prod_nonneg fun i _ => by split; exact zero_le_one; exact hμ _ _)
  · rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    split
    · simp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ _ _)]
    exact mul_le_of_le_one_right (hμ _ _) (hσ _ _)
  · rw [norm_prod]
    let a (f : E) := ‖if meets G r f ∨ meets G s f then 1 else val G F x f‖
    refine le_trans (b := ∏ f ∈ ({e} : Finset E), a f) ?_ ?_
    · apply prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun _ _ => norm_nonneg _)
      intro f _ hne
      have hf : f ≠ e := by simpa using hne
      split
      · simp
      · exact hF f hf _
    · rw [prod_singleton]
      dsimp [a]
      split <;> simp

/-- Both row energies use the same outer weight, even when the
distinguished edge has one endpoint in each neighborhood. -/
def energy (r s : V) (e : E) : ℝ :=
  (Fintype.card D : ℝ)⁻¹ ^ 2 *
    ∑ x : V → D, outside G μ F r s e x * ‖star G μ σ F r x‖ ^ 2

theorem pair_estimate [Nonempty D] (hμ : ∀ i a, 0 ≤ μ i a) (hσ : ∀ i a, ‖σ i a‖ ≤ 1)
    {r s : V} (hne : r ≠ s) (h : ¬ Joined G r s)
    (e : E) (hF : ∀ f, f ≠ e → ∀ a, ‖F f a‖ ≤ 1) :
    ‖total G μ σ F‖ ≤ (energy G μ σ F r s e + energy G μ σ F s r e) / 2 := by
  rw [factor G μ σ F hne h, norm_mul, norm_pow, norm_inv, Complex.norm_natCast,
    energy, energy, ← mul_add, mul_div_assoc, ← Finset.sum_add_distrib, Finset.sum_div]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
    (sq_nonneg _)
  have he : outside G μ F s r e x = outside G μ F r s e x := by
    unfold outside
    simp_rw [or_comm (a := _ = s), or_comm (a := meets G s e)]
  rw [he, norm_mul, norm_mul, mul_assoc]
  have ho := other_le G μ σ F hμ hσ r s e hF x
  refine (mul_le_mul_of_nonneg_right ho (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖star G μ σ F r x‖ -
    ‖star G μ σ F s x‖)]) ((norm_nonneg _).trans ho)

end Entangled.Atom
