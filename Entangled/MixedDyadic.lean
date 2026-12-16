module

public import Entangled.MixedStep

/-!
# The frozen dyadic refinement of one product block

A common column index can be obtained by padding with zeros. Each
function in the block takes two cell indices. Their row and column
weights are already included in the matrix entries. At a row child we
may retain all rows, with zero kernel on those outside the child.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {I J E Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq E] [Fintype Ω] {q : ℕ} [NeZero q]

def rowEdges (F : E → Matrix I J ℝ) (x : I → Fin q) (a : Fin q) (e : E) :=
  rowChild (F e) x a

def larger (q : ℕ) (r : I → ℝ) (i : I) := Real.sqrt q * r i

omit [Fintype I] [DecidableEq I] in
theorem larger_pos {r : I → ℝ} (hr : ∀ i, 0 < r i) (i : I) :
    0 < larger q r i :=
  mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))) (hr i)

omit [DecidableEq J] [NeZero q] in
theorem child_sq (F : Matrix I J ℝ) (x : I → Fin q) (a : Fin q) (i : I) :
    rowSq (rowChild F x a) i ≤ q * rowSq F i := by
  rw [rowChild, weightedRows_sq _ (split_lower x a)]
  exact mul_le_mul_of_nonneg_right (split_upper _ _ _) (rowSq_nonneg _ _)

omit [DecidableEq J] [NeZero q] in
theorem child_norm {r : I → ℝ} {F : Matrix I J ℝ} (h : ∀ i, rowSq F i ≤ r i ^ 2)
    (x : I → Fin q) (a : Fin q) (i : I) :
    rowSq (rowChild F x a) i ≤ larger q r i ^ 2 := by
  rw [larger, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (child_sq _ _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg q))

omit [DecidableEq J] [NeZero q] in
theorem child_log {δ : ℝ} (hd : 0 < δ) (F : Matrix I J ℝ)
    (x : I → Fin q) (a : Fin q) :
    logSize δ (rowChild F x a) ≤ 1 + Real.log (1 + q * energy F / δ) := by
  have he : energy (rowChild F x a) ≤ q * energy F := by
    change (∑ i, rowSq (rowChild F x a) i) ≤ q * ∑ i, rowSq F i
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => child_sq F x a i
  have hh := energy_nonneg (rowChild F x a)
  exact add_le_add_right (Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right he hd.le) _)) _

omit [Fintype J] [DecidableEq E] [DecidableEq J] in
theorem child_block (r : I → ℝ) (F : E → Matrix I J ℝ) {s : Finset E}
    (hs : s.Nonempty) (x : I → Fin q) (a : Fin q) :
    block (larger q r) (rowEdges F x a) s = rowChild (block r F s) x a := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hn := (Real.sqrt_pos.mpr hq).ne'
  ext i k
  simp only [block, of_apply, grouped, rowEdges, rowChild, weightedRows_entry,
    larger, Pi.one_apply, mul_one, splitDir, add_sub_cancel]
  by_cases h : a = x i
  · simp only [ite_eq_left h, mul_div_mul_left _ _ hn, mul_assoc]
  · have : Nonempty ↥s := hs.to_subtype
    simp [h, hs.ne_empty]

def columnDir (y : E → J → Fin q) (v : E → Ω → Fin q) (ω : Ω) (e : E) :=
  splitDir (y e) (v e ω)

/-- Realized child matrices, with the old weights held fixed. -/
def frozen (F : E → Matrix I J ℝ) (x : I → Fin q) (y : E → J → Fin q)
    (u : Ω → Fin q) (v : E → Ω → Fin q) (ω : Ω) :=
  change (rowEdges F x (u ω)) (columnDir y v ω)

/-- Conditional loss term, after revealing the row digit. -/
def loss (δ : ℝ) (F : E → Matrix I J ℝ) (s : Finset E) (x : I → Fin q)
    (y : E → J → Fin q) (v : E → Ω → Fin q) (a : Fin q) (ω : Ω) :=
  edgeCost δ (rowEdges F x a) s (columnDir y v ω)

omit [DecidableEq E] in
theorem loss_budget {δ : ℝ} (hd : 0 < δ) (F : E → Matrix I J ℝ) (s : Finset E)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    {u : Ω → Fin q} {v : E → Ω → Fin q}
    (h : ∀ e ∈ s, ∀ a b, (∑ ω, if (u ω, v e ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : E → J → Fin q) :
    (∑ ω, p ω * loss δ F s x y v (u ω) ω) ≤
      4 * (q : ℝ) * ((∑ ω, p ω * ∑ e ∈ s, potential δ (frozen F x y u v ω e)) -
        ∑ e ∈ s, potential δ (F e)) := by
  simp only [loss, edgeCost, Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rhs; lhs; rw [sum_comm]
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro e he
  exact edge_column_budget hd (F e) hp ht (h e he) x (y e)

/-- One-step Bellman functional for a bounded block, with a fixed global
upper bound Λ on logSize after revealing the row digit. -/
def augmented (δ Λ : ℝ) (q : ℕ) (r : I → ℝ) (F : E → Matrix I J ℝ) (s : Finset E) :=
  potential δ (block r F s) +
    (4 * q * columnConstant q s * Λ) * ∑ e ∈ s, potential δ (F e)

theorem conditional_block {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hs : s.Nonempty)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {δ Λ : ℝ} (hd : 0 < δ)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {u : Ω → Fin q} {v : E → Ω → Fin q}
    (h : ∀ e ∈ s, ∀ a b, (∑ ω, if (u ω, v e ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : E → J → Fin q)
    (hl : 1 + Real.log (1 + q * energy (block r F s) / δ) ≤ Λ) :
    (∑ ω, p ω * potential δ (rowChild (block r F s) x (u ω))) ≤
      (∑ ω, p ω * potential δ (block (larger q r) (frozen F x y u v ω) s)) +
      columnConstant q s * Λ * ∑ ω, p ω * loss δ F s x y v (u ω) ω := by
  obtain ⟨e,he⟩ := id hs
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hu := conditional_mass (h e he)
  let d := columnDir y v
  let G (a : Fin q) (ω : Ω) :=
    potential δ (block (larger q r) (change (rowEdges F x a) (d ω)) s)
  let H (a : Fin q) (ω : Ω) := columnConstant q s * Λ * loss δ F s x y v a ω
  have hc : 0 ≤ columnConstant q s := by unfold columnConstant; positivity
  have hh (a) : potential δ (rowChild (block r F s) x a) ≤
      (∑ ω, conditional p u a ω * G a ω) + ∑ ω, conditional p u a ω * H a ω := by
    have hu' (i) (hi : i ∈ s) := child_norm (hf i hi) x a
    have hstep := column_expectation (larger_pos (q := q) hr) (F := rowEdges F x a)
      hu' hd hq (conditional_nonneg hp u a) (hu a) d
      (fun ω i _ => split_lower (y i) (v i ω)) (fun ω i _ => split_upper (y i) (v i ω))
      (fun i hi => conditional_center (h i hi) a (y i))
    dsimp only at hstep
    rw [child_block r F hs x a] at hstep
    apply hstep.trans
    apply add_le_add le_rfl
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro ω _
    unfold H loss
    rw [mul_left_comm (conditional _ _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((child_log hd _ _ _).trans hl) hc)
      (mul_nonneg (conditional_nonneg hp u a ω) (edgeCost_nonneg hd _ _ _))
  apply (conditional_increase hu _ G H hh).trans_eq
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- At each parent, the augmented potential pays for its full row
Hessian. Only edgewise row–column uniformity is used. -/
theorem frozen_step {r : I → ℝ} (hr : ∀ i, 0 < r i)
    {F : E → Matrix I J ℝ} {s : Finset E} (hs : s.Nonempty)
    (hf : ∀ e ∈ s, ∀ i, rowSq (F e) i ≤ r i ^ 2)
    {δ Λ : ℝ} (hd : 0 < δ) (hΛ : 0 ≤ Λ)
    {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (ht : ∑ ω, p ω = 1)
    {u : Ω → Fin q} {v : E → Ω → Fin q}
    (h : ∀ e ∈ s, ∀ a b, (∑ ω, if (u ω, v e ω) = (a,b) then p ω else 0) = 1/(q : ℝ)^2)
    (x : I → Fin q) (y : E → J → Fin q)
    (σ : Fin q → ℝ) (hσ : ∀ a, |σ a| ≤ 1) (hz : ∑ a, σ a = 0)
    (hl : 1 + Real.log (1 + q * energy (block r F s) / δ) ≤ Λ) :
    rowHessian δ (block r F s) (diagonal (fun i => σ (x i))) ≤
      8 * ((∑ ω, p ω * augmented δ Λ q (larger q r) (frozen F x y u v ω) s) -
        augmented δ Λ q r F s) := by
  obtain ⟨e,he⟩ := id hs
  have hrw := row_split hd (block r F s) x σ hσ hz
  rw [← row_uniform p u (v e) (h e he)
    (fun a => potential δ (rowChild (block r F s) x a))] at hrw
  have hc := conditional_block hr hs hf hd hp h x y hl
  have hcost : 0 ≤ columnConstant q s * Λ := by unfold columnConstant; positivity
  have he' := mul_le_mul_of_nonneg_left (loss_budget hd F s hp ht h x y) hcost
  simp only [augmented, mul_add (p _), sum_add_distrib]
  simp_rw [mul_left_comm (p _) (4 * (q : ℝ) * columnConstant q s * Λ), ← Finset.mul_sum]
  linarith only [hrw, hc, he']

end Entangled.Spectral
