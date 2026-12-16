module

public import Entangled.MixedDyadic

/-!
# The two-block refinement

The auxiliary single-edge potentials are grouped according to the two
parts of the star. The loss of each part is paid for independently.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J E Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq E] [Fintype Ω] {q : ℕ} [NeZero q]

omit [Fintype J] [DecidableEq J] [DecidableEq E] in
theorem child_two (r : I → ℝ) (F : E → Matrix I J ℝ) {s t : Finset E}
    (hs : s.Nonempty) (ht : t.Nonempty) (x : I → Fin q) (a : Fin q) :
    twoBlocks (larger q r) (rowEdges F x a) s t = rowChild (twoBlocks r F s t) x a := by
  rw [twoBlocks, child_block r F hs x a, child_block r F ht x a]
  ext i j
  cases j <;> simp only [twoBlocks, rowChild, weightedRows_entry, fromCols_apply_inl,
    fromCols_apply_inr]

def augmentedTwo (δ Λ : ℝ) (q : ℕ) (r : I → ℝ) (F : E → Matrix I J ℝ) (s t : Finset E) :=
  potential δ (twoBlocks r F s t) +
    (4 * q * columnConstant q s * Λ) * (∑ e ∈ s, potential δ (F e)) +
    (4 * q * columnConstant q t * Λ) * (∑ e ∈ t, potential δ (F e))

theorem conditional_two {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ e i, rowSq (F e) i ≤ r i ^ 2)
    {δ Λ : ℝ} (hd : 0 < δ)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {u : Ω → Fin q} {v : E → Ω → Fin q}
    (h : ∀ e a b, (∑ ω, if (u ω, v e ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : E → J → Fin q)
    (hl : 1 + Real.log (1 + q * energy (twoBlocks r F s t) / δ) ≤ Λ) :
    (∑ ω, p ω * potential δ (rowChild (twoBlocks r F s t) x (u ω))) ≤
      (∑ ω, p ω * potential δ (twoBlocks (larger q r) (frozen F x y u v ω) s t)) +
      (columnConstant q s * Λ * (∑ ω, p ω * loss δ F s x y v (u ω) ω) +
       columnConstant q t * Λ * (∑ ω, p ω * loss δ F t x y v (u ω) ω)) := by
  obtain ⟨e,_⟩ := id hs
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hu := conditional_mass (h e)
  let d := columnDir y v
  let G (a : Fin q) (ω : Ω) :=
    potential δ (twoBlocks (larger q r) (change (rowEdges F x a) (d ω)) s t)
  let H (a : Fin q) (ω : Ω) := columnConstant q s * Λ * loss δ F s x y v a ω +
    columnConstant q t * Λ * loss δ F t x y v a ω
  have hh (a) : potential δ (rowChild (twoBlocks r F s t) x a) ≤
      (∑ ω, conditional p u a ω * G a ω) + ∑ ω, conditional p u a ω * H a ω := by
    have hu' (i) := child_norm (hf i) x a
    have hstep := column_expectation_two (larger_pos (q := q) hr) (F := rowEdges F x a)
      s t hu' hd hq (conditional_nonneg hp u a) (hu a) d
      (fun ω i => split_lower (y i) (v i ω)) (fun ω i => split_upper (y i) (v i ω))
      (fun i => conditional_center (h i) a (y i))
    dsimp only at hstep
    rw [child_two r F hs ht x a] at hstep
    apply hstep.trans
    apply add_le_add le_rfl
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (conditional_nonneg hp u a ω)
    have haux (l : Finset E) :
        columnConstant q l * logSize δ (rowChild (twoBlocks r F s t) x a) *
          edgeCost δ (rowEdges F x a) l (d ω) ≤
        columnConstant q l * Λ * loss δ F l x y v a ω :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((child_log hd _ _ _).trans hl)
          (by unfold columnConstant; positivity))
        (edgeCost_nonneg hd _ _ _)
    exact add_le_add (haux s) (haux t)
  apply (conditional_increase hu _ G H hh).trans_eq
  congr 1
  unfold H
  simp only [mul_add, sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Two-block version of `frozen_step`, including all three trace increments. -/
theorem frozen_step_two {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s t : Finset E} (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ e i, rowSq (F e) i ≤ r i ^ 2)
    {δ Λ : ℝ} (hd : 0 < δ) (hΛ : 0 ≤ Λ)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (htot : ∑ ω, p ω = 1)
    {u : Ω → Fin q} {v : E → Ω → Fin q}
    (h : ∀ e a b, (∑ ω, if (u ω, v e ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : E → J → Fin q)
    (σ : Fin q → ℝ) (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0)
    (hl : 1 + Real.log (1 + q * energy (twoBlocks r F s t) / δ) ≤ Λ) :
    rowHessian δ (twoBlocks r F s t) (diagonal (fun i => σ (x i))) ≤
      8 * ((∑ ω, p ω * augmentedTwo δ Λ q (larger q r) (frozen F x y u v ω) s t) -
        augmentedTwo δ Λ q r F s t) := by
  obtain ⟨e,_⟩ := id hs
  have hrw := row_split hd (twoBlocks r F s t) x σ hσ hz
  rw [← row_uniform p u (v e) (h e)
    (fun a => potential δ (rowChild (twoBlocks r F s t) x a))] at hrw
  have hc := conditional_two hr hs ht hf hd hp h x y hl
  have hcost (l : Finset E) : 0 ≤ columnConstant q l * Λ := by unfold columnConstant; positivity
  have hb (l : Finset E) := mul_le_mul_of_nonneg_left
    (loss_budget hd F l hp htot (fun e _ => h e) x y) (hcost l)
  simp only [augmentedTwo, mul_add (p _), sum_add_distrib]
  simp_rw [mul_left_comm (p _) (4 * (q : ℝ) * columnConstant q s * Λ),
    mul_left_comm (p _) (4 * (q : ℝ) * columnConstant q t * Λ), ← Finset.mul_sum]
  linarith only [hrw, hc, hb s, hb t]

end Entangled.Spectral
