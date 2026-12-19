module

public import Entangled.GraphIncData

/-!
# Restoring the factor K in a triangle

The factor lies on the first diagonal multiplier when only one
vertex meets the distinguished edge. Otherwise it lies on the third
matrix. Restoring it leaves the other matrices and multipliers unchanged.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e D K B)

omit [Fintype V] [DecidableEq V] in
theorem normal_restore (x : D × D) : K * d.normal e x = d.F e x := by
  rw [normal, ite_eq_left rfl, mul_div_cancel₀ _ (zero_lt_one.trans_le d.size).ne']

omit [Fintype V] [DecidableEq V] in
theorem normal_except {f : E} (hf : f ≠ e) : d.normal f = d.F f := by
  funext x
  rw [normal, ite_eq_right hf]

omit [Fintype V] in
theorem normal_mat (hs : ¬ touch G s e) (r : V) :
    mat G d.μ d.normal s r = mat G d.μ d.F s r := by
  have he (a b : D) : link G d.normal s r a b = link G d.F s r a b := by
    refine prod_congr rfl fun f _ => ?_
    by_cases h : f = e
    · subst f
      simp [side, hs]
    simp only [side, d.normal_except h]
  exact congrArg (matrixOf (d.μ s) (d.μ r)) (funext fun a => funext (he a))

omit [Fintype V] in
theorem normal_link_restore (hr : touch G r e) (hrt : r ≠ t) (a c : D) :
    (if touch G t e then K else 1) * link G d.normal r t a c = link G d.F r t a c := by
  by_cases ht : touch G t e
  · rw [ite_eq_left ht, link_eq G d.normal hrt e hr ht, link_eq G d.F hrt e hr ht]
    split <;> exact d.normal_restore _
  rw [ite_eq_right ht, one_mul]
  refine prod_congr rfl fun f _ => ?_
  by_cases h : f = e
  · subst f
    simp [side, ht]
  simp only [side, d.normal_except h]

omit [Fintype V] in
theorem normal_third (hr : touch G r e) (hrt : r ≠ t) :
    (if touch G t e then K else 1) • mat G d.μ d.normal r t = mat G d.μ d.F r t := by
  ext a c
  simp only [Matrix.smul_apply, smul_eq_mul, mat, matrixOf, Matrix.of_apply]
  rw [← d.normal_link_restore hr hrt a c]
  ring

omit [Fintype V] in
theorem normal_multiplier_restore (hr : touch G r e) (hs : ¬ touch G s e)
    (t : V) (x : V → D) (a : D) :
    (if touch G t e then 1 else K) * multiplier G d.σ d.normal r s t x a =
      multiplier G d.σ d.F r s t x a := by
  classical
  rw [multiplier, multiplier, mul_left_comm, ← mul_prod_erase _ _ (mem_univ e),
    ← mul_prod_erase _ (incident G d.F r s t x a) (mem_univ e), ← mul_assoc _ (incident G d.normal r s t x a e)]
  have hi : (if touch G t e then 1 else K) * incident G d.normal r s t x a e =
      incident G d.F r s t x a e := by
    by_cases ht : touch G t e
    · simp [ht, incident]
    simp only [incident, hr, hs, ht, not_false_eq_true, and_self, ite_true, ite_false, edgeVal]
    exact d.normal_restore _
  rw [hi]
  refine congrArg (d.σ r a * ·) (congrArg (incident G d.F r s t x a e * ·) ?_)
  refine prod_congr rfl fun f hf => ?_
  simp only [incident, edgeVal, d.normal_except (mem_erase.mp hf).1]

variable [DecidableEq D]

omit [Fintype V] in
theorem normal_block_restore (hr : touch G r e) (hs : ¬ touch G s e)
    (t : V) (x : V → D) (y : D) :
    (if touch G t e then 1 else K) • block G d.σ d.normal r s t r x y =
      block G d.σ d.F r s t r x y := by
  ext a b
  simp only [block, diagV, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    exact d.normal_multiplier_restore hr hs t _ _
  · simp [hab]

omit [Fintype V] in
theorem normal_block_third (hr : touch G r e) (s t : V) (x : V → D) (y : D) :
    block G d.σ d.normal t r s r x y = block G d.σ d.F t r s r x y := by
  unfold block diagV
  refine congrArg diagonal (funext fun a => congrArg (d.σ t a * ·) ?_)
  refine prod_congr rfl fun f _ => ?_
  by_cases h : f = e
  · subst f
    simp [incident, hr]
  simp only [incident, edgeVal, d.normal_except h]

end Entangled.Atom.Triangle.Local
