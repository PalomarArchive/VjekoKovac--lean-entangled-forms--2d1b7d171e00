module

public import Entangled.AtomTriangleSplit

/-!
# Outer products for the weighted star estimate

The two products U and W are obtained by partitioning the incident
exterior edges. Their bounds and the identity in the two groups of
variables construct a star for the untruncated Hessian.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable (G : Graph V E) (σ : V → D → ℝ) (F : E → D × D → ℝ)

def leftPart (r s t v : V) (x : V → D) (a : D) : ℝ :=
  ∏ e, if touch G v e ∧ v ≠ r then 1 else incident G F r s t x a e

def rightPart (r s t v : V) (y a : D) : ℝ :=
  ∏ e, if touch G v e ∧ v ≠ r then incident G F r s t (fun _ => y) a e else 1

omit [Fintype V] [Fintype D] in
theorem part_product (r s t v : V) (x : V → D) (y a : D) :
    leftPart G F r s t v x a * rightPart G F r s t v y a =
      ∏ e, incident G F r s t (update x v y) a e := by
  rw [leftPart, rightPart, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  by_cases hv : v = r
  · subst v; simp [incident]
  by_cases h : touch G v e
  · simp only [h, hv, ne_eq, not_false_eq_true, and_self, ↓reduceIte, one_mul]
    unfold incident
    split
    · rename_i ht
      rcases ends G hv e h ht.1 with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [edgeVal,hl,hr,hv]
    · rfl
  simp only [h, false_and, ↓reduceIte, mul_one]
  rw [incident, incident, update_comm hv, val_away G F _ v y e h]

def BoundedAt (r : V) : Prop := ∀ e, touch G r e → ∀ a, |F e a| ≤ 1

omit [Fintype V] [Fintype D] in
theorem incident_bound {r : V} (h : BoundedAt G F r) (s t : V)
    (x : V → D) (a : D) (e : E) : |incident G F r s t x a e| ≤ 1 := by
  unfold incident
  split
  · rename_i he
    exact h e he.1 _
  · simp

omit [Fintype V] [Fintype D] in
theorem product_bound (f : E → ℝ) (h : ∀ e, |f e| ≤ 1) :
    |∏ e, f e| ≤ 1 := by
  rw [abs_prod]
  simpa using prod_le_prod₀ (s := (univ : Finset E)) (fun e _ => abs_nonneg (f e)) (fun e _ => h e)

omit [Fintype V] [Fintype D] in
theorem leftPart_bound {r : V} (h : BoundedAt G F r) (s t v : V)
    (x : V → D) (a : D) : |leftPart G F r s t v x a| ≤ 1 := by
  apply product_bound
  intro e
  split
  · simp
  exact incident_bound G F h _ _ _ _ _

omit [Fintype V] [Fintype D] in
theorem rightPart_bound {r : V} (h : BoundedAt G F r) (s t v : V)
    (y a : D) : |rightPart G F r s t v y a| ≤ 1 := by
  apply product_bound
  intro e
  split
  · exact incident_bound G F h _ _ _ _ _
  simp

theorem scale_bound {p x : ℝ} (hp : 0 ≤ p) (h : |x| ≤ 1) :
    (Real.sqrt p * x)^2 ≤ p := by
  rw [mul_pow,Real.sq_sqrt hp]
  exact mul_le_of_le_one_right hp (by simpa using pow_le_pow_left₀ (abs_nonneg x) h 2)

def star [DecidableEq D] {r : V} (h : BoundedAt G F r) (s t v : V)
    (m : (V → D) → ℝ) (n : D → ℝ) (hm : ∀ x, 0 ≤ m x) (hn : ∀ y, 0 ≤ n y) :
    Modes.Star m n (block G σ F r s t v) where
  U x a := Real.sqrt (m x) * leftPart G F r s t v x a
  W y a := Real.sqrt (n y) * rightPart G F r s t v y a
  D := diagonal (σ r)
  symm := diagonal_transpose _
  first x a := scale_bound (hm x) (leftPart_bound G F h s t v x a)
  second y a := scale_bound (hn y) (rightPart_bound G F h s t v y a)
  join x y := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, block, diagV]
    by_cases hab : a = b
    · subst b
      rw [diagonal_apply_eq,diagonal_apply_eq,multiplier, ← part_product]
      ring
    simp [hab]

omit [Fintype V] [Fintype D] in
theorem mask [DecidableEq D] {r : V} (h : BoundedAt G F r)
    (hσ : ∀ a, |σ r a| ≤ 1) {M : ℝ} (hM : 1 ≤ M) (s t v : V)
    (x : V → D) (y : D) : Modes.Mask (block G σ F r s t v x y) M := by
  refine ⟨_,rfl,fun a => ?_⟩
  have he : |multiplier G σ F r s t (update x v y) a| ≤ 1 := by
    rw [multiplier, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hσ a)).trans
      (product_bound _ (incident_bound G F h _ _ _ _))
  apply le_trans _ hM
  simpa using pow_le_pow_left₀ (abs_nonneg _) he 2

end Entangled.Atom.Triangle
