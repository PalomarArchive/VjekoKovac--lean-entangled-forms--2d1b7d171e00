module

public import Entangled.PlaneColumn

/-!
# Uniform coefficients of the plane fields

Split the two prescribed pairings into their coordinate directions.
This gives finite constants depending only on the list of linear forms,
without using transversality for pairs outside the star.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Finset

variable {V D : Type} [DecidableEq V] [Fintype V] (L : Forms V)

/-- The two columns of the solution map of the equations for vᵢ. -/
def basisField (r i : V) (a b : ℝ) : Plane :=
  if i = r then Heat.row (covector L r) a
  else Heat.col (covector L r) (covector L i) a b

def fieldCost : ℝ :=
  2 * ∑ r, ∑ i, (‖basisField L r i 1 0‖ + ‖basisField L r i 0 1‖)

def velocityCost : ℝ :=
  1 + (∑ j, ‖(L j).toContinuousLinearMap‖) * fieldCost L

theorem fieldCost_nonneg : 0 ≤ fieldCost L := by
  unfold fieldCost
  positivity

theorem velocityCost_one : 1 ≤ velocityCost L := by
  exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
    (fieldCost_nonneg L))

variable (R : Reference V D)

omit [Fintype V] in
theorem field_split (r i : V) (β : ℝ) :
    R.field L r β i = (R.α r + β) • basisField L r i 1 0 +
      (R.α i + β) • basisField L r i 0 1 := by
  unfold field basisField
  by_cases hi : i = r
  · simp only [ite_eq_left hi]
    ext <;> simp only [Heat.row, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  simp only [ite_eq_right hi]
  ext <;> simp only [Heat.col, Heat.row, Heat.eval, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> ring

theorem field_bound (r i : V) {β : ℝ} (hb : 0 ≤ β) (ha : ∀ i, R.α i ≤ 2) :
    ‖R.field L r β i‖ ≤ fieldCost L * (1+β) := by
  let A (a b : V) := ‖basisField L a b 1 0‖ + ‖basisField L a b 0 1‖
  have hn (a b : V) : 0 ≤ A a b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : A r i ≤ ∑ a, ∑ b, A a b :=
    (single_le_sum (f := A r) (fun b _ => hn r b) (mem_univ i)).trans
      (single_le_sum (f := fun a => ∑ b, A a b)
        (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ r))
  have hv (j : V) : ‖R.α j + β‖ ≤ 2 * (1+β) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (R.pos j).le hb)]
    linarith only [hb,ha j]
  rw [field_split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hv r) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hv i) (norm_nonneg _))).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (1+β))).trans_eq
    (by unfold fieldCost A; ring)

theorem velocity_bound (r i j : V) {β : ℝ} (hb : 0 ≤ β) (ha : ∀ i, R.α i ≤ 2) :
    |R.velocity L r β i j| ≤ velocityCost L * (1+β) := by
  have hn : ‖(L j).toContinuousLinearMap‖ ≤ ∑ u, ‖(L u).toContinuousLinearMap‖ :=
    single_le_sum (f := fun u => ‖(L u).toContinuousLinearMap‖)
      (fun _ _ => norm_nonneg _) (mem_univ j)
  have hf : |L j (R.field L r β i)| ≤ (∑ u, ‖(L u).toContinuousLinearMap‖) *
      (fieldCost L * (1+β)) := by
    rw [← Real.norm_eq_abs]
    exact ((L j).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hn (R.field_bound L r i hb ha) (norm_nonneg _) (by positivity))
  have ht : |if i = j then β else 0| ≤ 1 + β := by
    split <;> simp only [abs_zero, abs_of_nonneg hb] <;> linarith
  refine (abs_sub _ _).trans ((add_le_add hf ht).trans_eq ?_)
  unfold velocityCost
  ring

theorem velocity_pair_bound (r i j : V) {β : ℝ} (hb : 0 ≤ β) (ha : ∀ i, R.α i ≤ 2) :
    |R.velocity L r β i j + R.velocity L r β j i| ≤ 2 * velocityCost L * (1+β) := by
  refine (abs_add_le _ _).trans ((add_le_add (R.velocity_bound L r i j hb ha)
    (R.velocity_bound L r j i hb ha)).trans_eq ?_)
  ring

end Entangled.ContinuousGrid.Reference
