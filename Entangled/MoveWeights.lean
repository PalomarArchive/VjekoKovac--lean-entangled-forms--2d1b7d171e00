module

public import Entangled.MoveBlock
public import Entangled.EnlargedCells
public import Entangled.ShiftReweight

/-!
# Logarithmic speeds in the enlarged measures

A weight curve is differentiated at parameter zero. Only its value and
derivative at that point enter the bounds. Write w = M at all unchanged
vertices, so that γ = w/M simultaneously describes every density.
The reference measures are held fixed, as required in §4.3.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Finset

structure Weights (V D : Type) [Fintype D] (ν : V → D → ℝ) (τ : ℝ) where
  a : V
  b : V
  distinct : a ≠ b
  M : ℝ → ℝ
  dM : ℝ
  w : ℝ → V → D → ℝ
  dw : V → D → ℝ
  diffM : HasDerivAt M dM 0
  diffw : ∀ i x, HasDerivAt (fun s => w s i x) (dw i x) 0
  other : ∀ i, i ≠ a → i ≠ b → ∀ s x, w s i x = M s
  cutoff : 0 < τ
  low : τ ≤ M 0
  high : M 0 ≤ 1
  floor : ∀ i x, τ/2 ≤ w 0 i x
  ref : ∀ i x, 0 ≤ ν i x
  avg : ∀ i, ∑ x, ν i x * w 0 i x ≤ M 0

namespace Weights
variable {V D : Type} [Fintype D] {ν : V → D → ℝ} {τ : ℝ}
    (W : Weights V D ν τ)

def γ (s : ℝ) (i : V) (x : D) := W.w s i x / W.M s

def dγ (i : V) (x : D) := (W.dw i x * W.M 0 - W.w 0 i x * W.dM) / W.M 0 ^ 2

def spend (i : V) := ∑ x, ν i x * |W.dw i x|

/-- The e of §4.3 for one weight-only differentiation. -/
def e := (|W.dM| + W.spend W.a + W.spend W.b) / W.M 0

def speed (i : V) (x : D) := |W.dM| / W.M 0 + |W.dw i x| / W.w 0 i x

theorem pos : 0 < W.M 0 := W.cutoff.trans_le W.low
theorem wpos (i : V) (x : D) : 0 < W.w 0 i x := (half_pos W.cutoff).trans_le (W.floor i x)
theorem γpos (i : V) (x : D) : 0 < W.γ 0 i x := div_pos (W.wpos _ _) W.pos
theorem spend_nonneg (i : V) : 0 ≤ W.spend i :=
  sum_nonneg fun x _ => mul_nonneg (W.ref i x) (abs_nonneg _)
theorem e_nonneg : 0 ≤ W.e :=
  div_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (W.spend_nonneg _))
    (W.spend_nonneg _)) W.pos.le

theorem me : W.M 0 * W.e = |W.dM| + W.spend W.a + W.spend W.b :=
  mul_div_cancel₀ _ W.pos.ne'

theorem dM_le : |W.dM| ≤ W.M 0 * W.e := by
  rw [W.me]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (W.spend_nonneg _)) (W.spend_nonneg _)

theorem speed_nonneg (i : V) (x : D) : 0 ≤ W.speed i x :=
  add_nonneg (div_nonneg (abs_nonneg _) W.pos.le) (div_nonneg (abs_nonneg _) (W.wpos i x).le)

theorem γ_deriv (i : V) (x : D) : HasDerivAt (fun s => W.γ s i x) (W.dγ i x) 0 :=
  (W.diffw i x).div W.diffM W.pos.ne'

theorem mass (i : V) : ∑ x, ν i x * W.γ 0 i x ≤ 1 := by
  simp only [γ, ← mul_div_assoc, ← sum_div]
  exact (div_le_one W.pos).mpr (W.avg i)

theorem spend_le (i : V) : W.spend i ≤ W.M 0 * W.e := by
  by_cases ha : i = W.a
  · rw [ha, W.me]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (abs_nonneg _)) (W.spend_nonneg _)
  by_cases hb : i = W.b
  · rw [hb, W.me]
    exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (W.spend_nonneg _))
  have hd (x : D) : W.dw i x = W.dM := by
    have hu := W.diffw i x
    simp only [W.other i ha hb] at hu
    exact hu.unique W.diffM
  have ht := W.avg i
  simp only [W.other i ha hb, ← sum_mul] at ht
  have hν : ∑ x, ν i x ≤ 1 := (mul_le_mul_iff_left₀ W.pos).mp (by rwa [one_mul])
  simp only [spend, hd, ← sum_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hν).trans W.dM_le

/-- Absorbing the logarithmic derivative of an endpoint weight into
the enlarged measure cancels the endpoint denominator exactly. -/
theorem weighted_log (i : V) :
    ∑ x, ν i x * W.γ 0 i x * (|W.dw i x| / W.w 0 i x) = W.spend i / W.M 0 := by
  rw [spend, sum_div]
  refine sum_congr rfl fun x _ => ?_
  unfold γ
  have := W.wpos i x
  have := W.pos
  field_simp

theorem speed_mass (i : V) :
    ∑ x, ν i x * W.γ 0 i x * W.speed i x ≤ 2 * W.e := by
  simp only [speed, mul_add, sum_add_distrib, W.weighted_log, ← sum_mul]
  rw [two_mul]
  apply add_le_add
  · refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) W.pos.le) (W.mass i)).trans ?_
    exact (div_le_iff₀' W.pos).mpr W.dM_le
  · exact (div_le_iff₀' W.pos).mpr (W.spend_le i)

theorem dγ_le (i : V) (x : D) : |W.dγ i x| ≤ W.γ 0 i x * W.speed i x := by
  have hw := W.wpos i x
  have hm := W.pos
  rw [dγ, abs_div, abs_of_pos (pow_pos hm _)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hw, γ, speed]
  field_simp
  ring

theorem motion (i : V) : ∑ x, ν i x * |W.dγ i x| ≤ 2 * W.e := by
  refine le_trans (sum_le_sum fun x _ => ?_) (W.speed_mass i)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (W.dγ_le _ _) (W.ref _ _)

end Weights
end Entangled.Motion
