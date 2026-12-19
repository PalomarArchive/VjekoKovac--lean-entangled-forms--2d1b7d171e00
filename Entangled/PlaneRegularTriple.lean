module

public import Entangled.MoveScalar

/-!
# Scalar Hessians and the removal of the exterior label

The second derivative inserts the signed factors into the six ordered
pairs of distinct positions of the trilinear form. The same product
majorant applies to every such term.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Finset

variable {V D : Type} [Fintype V] [Fintype D]

theorem scalar_second_variation (r i : V) (K : D → D → ℝ) (X Y Z : V → D → ℝ) :
    fderiv ℝ (fderiv ℝ (scalar r i K)) X Y Z =
      (scalarTriple K (Y r) (X r) (Z i) + scalarTriple K (X r) (Y r) (Z i)) +
      ((scalarTriple K (Z r) (X r) (Y i) + scalarTriple K (Z r) (Y r) (X i)) +
       (scalarTriple K (X r) (Z r) (Y i) + scalarTriple K (Y r) (Z r) (X i))) := by
  let W (s : ℝ) := X + s • Y
  have hw : HasDerivAt W Y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add X
  have he : W 0 = X := by simp [W]
  have h (j : V) (a : D) : HasDerivAt (fun s => W s j a) (Y j a) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hw j) a
  have z (j : V) (a : D) : HasDerivAt (fun _ : ℝ => Z j a) ((0 : D → ℝ) a) 0 :=
    hasDerivAt_const _ _
  have d := (((scalar_smooth r i K).fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) X).hasFDerivAt.comp_hasDerivAt_of_eq 0 hw he.symm
  have d' := d.clm_apply (hasDerivAt_const (0:ℝ) Z)
  simp only [Function.comp_apply, map_zero, add_zero, scalar_first_variation] at d'
  let wr (s : ℝ) := W s r
  let wi (s : ℝ) := W s i
  have d₁ := scalarTriple_deriv K (x := wr) (y := wr) (z := fun _ => Z i) (h r) (h r) (z i)
  have d₂ := scalarTriple_deriv K (x := fun _ => Z r) (y := wr) (z := wi) (z r) (h r) (h i)
  have d₃ := scalarTriple_deriv K (x := wr) (y := fun _ => Z r) (z := wi) (h r) (z r) (h i)
  have hd := d'.unique (d₁.fun_add (d₂.fun_add d₃))
  simpa [wr, wi, he, scalarTriple] using hd

variable [Zero D] [DecidableEq D] {K : D → D → ℝ} (hK : ∀ a b, |K a b| ≤ 1)
    (hl : ∀ b, K 0 b = 0) (hr : ∀ a, K a 0 = 0)
    {C : ℝ} (hC : 0 ≤ C) {μ ν : D → ℝ} (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    (hs : ∑ a, μ a = 1)

include hK hl hr hC hμ hν hs in
theorem scalarTriple_pair {x y z : D → ℝ}
    (hx : ∀ a, |x a| ≤ C * μ a) (hy : ∀ a, |y a| ≤ C * μ a)
    (hz : ∀ b, |z b| ≤ C * ν b) :
    |scalarTriple K x y z| ≤
      C^3 * ∑ a ∈ univ.erase 0, ∑ b ∈ univ.erase 0, μ a * ν b := by
  have hy' (b : D) : |∑ a, y a * K a b| ≤ C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : ∑ a, C * μ a = C := by rw [← mul_sum, hs, mul_one]
    refine le_trans (b := ∑ a, C * μ a) (sum_le_sum fun a _ => ?_) h.le
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hK a b)).trans (hy a)
  have he (b : D) :
      ∑ a, x a * K a b = ∑ a ∈ univ.erase 0, x a * K a b := by
    rw [← add_sum_erase _ _ (mem_univ 0), hl, mul_zero, zero_add]
  rw [scalarTriple, ← add_sum_erase _ _ (mem_univ 0)]
  simp only [hr, mul_zero, sum_const_zero, zero_add]
  rw [sum_comm (f := fun a b => μ a * ν b), mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [he, sum_mul, mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  have hh := (mul_le_of_le_one_right (abs_nonneg (x a)) (hK a b)).trans (hx a)
  exact (mul_le_mul (hz b) (mul_le_mul hh (hy' b) (abs_nonneg _) (mul_nonneg hC (hμ a)))
    (by positivity) (mul_nonneg hC (hν b))).trans_eq (by ring)


/-- Simultaneous majorant for the value, first variation, derivative of
the measure direction and every entry of the Hessian. -/
theorem scalar_dom [DecidableEq V] (R : Reference V D) (r i : V)
    (t : ℝ) (p : V → ℝ) (M : V → D → ℝ) (hn : ∀ j a, 0 ≤ M j a)
    (htotal : ∀ j, ∑ a, M j a = 1)
    (hK : ∀ a b, |K a b| ≤ 1) (hl : ∀ b, K 0 b = 0) (hr : ∀ a, K a 0 = 0)
    (hC : 0 ≤ C)
    (hx : ∀ j a, |R.mass t p j a| ≤ C * M j a)
    (hy : ∀ k j a, |t * R.first t p k j a| ≤ C * M j a)
    (hz : ∀ k j a, |t^2 * R.second t p k j a| ≤ C * M j a) :
    let E := scalar r i K
    let B := C^3 * ∑ a ∈ univ.erase 0, ∑ b ∈ univ.erase 0, M r a * M i b
    |E (R.mass t p)| ≤ B ∧ (∀ j, |R.A E t p j| ≤ 3 * B) ∧
      (∀ j, |R.P E t p j| ≤ 3 * B) ∧ (∀ j k, |R.Q E t p j k| ≤ 6 * B) := by
  intro E B
  let X := R.mass t p
  let Y (j : V) := t • R.first t p j
  let Z (j : V) := t^2 • R.second t p j
  let H (d : V → D → ℝ) := ∀ j a, |d j a| ≤ C * M j a
  have hb (x y z : V → D → ℝ) (hx : H x) (hy : H y) (hz : H z) :
      |scalarTriple K (x r) (y r) (z i)| ≤ B :=
    scalarTriple_pair hK hl hr hC (hn r) (hn i) (htotal r) (hx r) (hy r) (hz i)
  have hd (d : V → D → ℝ) (h : H d) : |fderiv ℝ E X d| ≤ 3 * B := by
    rw [show E = scalar r i K from rfl, scalar_first_variation]
    refine (abs_add_le _ _).trans ((add_le_add (hb X X d hx hx h)
      ((abs_add_le _ _).trans (add_le_add (hb d X X h hx hx) (hb X d X hx h hx)))).trans_eq ?_)
    ring
  refine ⟨?_,fun j => ?_,fun j => ?_,fun j k => ?_⟩
  · rw [show E = scalar r i K from rfl, scalar_eq_triple]
    exact hb X X X hx hx hx
  · simpa only [X, Y, map_smul, smul_eq_mul, A] using hd (Y j) (hy j)
  · simpa only [X, Z, map_smul, smul_eq_mul, P] using hd (Z j) (hz j)
  · have hh : |fderiv ℝ (fderiv ℝ E) X (Y k) (Y j)| ≤ 6 * B := by
      rw [show E = scalar r i K from rfl, scalar_second_variation]
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (hb (Y k) X (Y j) (hy k) hx (hy j))
          (hb X (Y k) (Y j) hx (hy k) (hy j))))
        ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (hb (Y j) X (Y k) (hy j) hx (hy k))
            (hb (Y j) (Y k) X (hy j) (hy k) hx)))
          ((abs_add_le _ _).trans (add_le_add (hb X (Y j) (Y k) hx (hy j) (hy k))
            (hb (Y k) (Y j) X (hy k) (hy j) hx)))))).trans_eq ?_)
      ring
    simpa only [Q, X, Y, map_smul, smul_apply, smul_eq_mul, sq, mul_assoc] using hh

end Entangled.ContinuousGrid.Reference
