module

public import Entangled.ShiftScalar

/-!
# Scalar motion in §4.3

The scalar potential is a trilinear form evaluated on two row measures
and one column measure. Its first variation replaces one of these three
measures by the corresponding signed measure. This works for arbitrary
finite alphabets and does not divide by cell masses.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Reference
open Finset

variable {V D : Type} [Fintype D]

/-- Cauchy–Schwarz in the row variable gives the single-edge estimate
for the scalar potential. -/
theorem scalar_size (r i : V) (K : D → D → ℝ) (X : V → D → ℝ)
    (hx : ∀ j a, 0 ≤ X j a) :
    scalar r i K X ≤ (∑ a, X r a) * ∑ a, ∑ b, X r a * X i b * K a b ^ 2 := by
  rw [scalar, Finset.sum_comm (f := fun a b => X r a * X i b * K a b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun a => X r a * K a b) (f := X r) (g := fun a => X r a * K a b ^ 2)
    univ (fun a _ => hx r a) (fun a _ => mul_nonneg (hx r a) (sq_nonneg _))
    (fun a _ => by exact le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_left h (hx i b)).trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum (s := univ) (a := X i b)]
  exact congrArg (_ * ·) (sum_congr rfl fun a _ => by ring)

theorem scalar_nonneg (r i : V) (K : D → D → ℝ) (X : V → D → ℝ)
    (hx : ∀ j a, 0 ≤ X j a) : 0 ≤ scalar r i K X :=
  sum_nonneg fun b _ => mul_nonneg (hx i b) (sq_nonneg _)

/-- The two row measures are kept separate to allow one signed insertion. -/
def scalarTriple (K : D → D → ℝ) (x y z : D → ℝ) : ℝ :=
  ∑ b, z b * ((∑ a, x a * K a b) * (∑ a, y a * K a b))

theorem scalar_eq_triple (r i : V) (K : D → D → ℝ) (X : V → D → ℝ) :
    scalar r i K X = scalarTriple K (X r) (X r) (X i) := by
  simp only [scalar, scalarTriple, sq]

private theorem weighted_sum_le (K : D → D → ℝ) (hK : ∀ a b, |K a b| ≤ 1) (x : D → ℝ)
    (b : D) : |∑ a, x a * K a b| ≤ ∑ a, |x a| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hK a b)

theorem scalarTriple_le (K : D → D → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    (x y z : D → ℝ) {a b c : ℝ} (hx : ∑ i, |x i| ≤ a)
    (hy : ∑ i, |y i| ≤ b) (hz : ∑ i, |z i| ≤ c) :
    |scalarTriple K x y z| ≤ c * (a * b) := by
  have ha := (Finset.sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (x i)).trans hx
  have hb := (Finset.sum_nonneg fun i (_ : i ∈ univ) => abs_nonneg (y i)).trans hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (mul_nonneg ha hb))
  rw [scalarTriple, Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    ((weighted_sum_le K hK x j).trans hx) ((weighted_sum_le K hK y j).trans hy)
    (abs_nonneg _) ha) (abs_nonneg _)

theorem scalarTriple_deriv (K : D → D → ℝ)
    {x y z : ℝ → D → ℝ} {x' y' z' : D → ℝ}
    (hx : ∀ a, HasDerivAt (fun s => x s a) (x' a) 0)
    (hy : ∀ a, HasDerivAt (fun s => y s a) (y' a) 0)
    (hz : ∀ b, HasDerivAt (fun s => z s b) (z' b) 0) :
    HasDerivAt (fun s => scalarTriple K (x s) (y s) (z s))
      (scalarTriple K (x 0) (y 0) z' +
        (scalarTriple K x' (y 0) (z 0) + scalarTriple K (x 0) y' (z 0))) 0 := by
  have dx (b : D) : HasDerivAt (fun s => ∑ a, x s a * K a b) (∑ a, x' a * K a b) 0 :=
    HasDerivAt.fun_sum fun a _ => (hx a).mul_const (K a b)
  have dy (b : D) : HasDerivAt (fun s => ∑ a, y s a * K a b) (∑ a, y' a * K a b) 0 :=
    HasDerivAt.fun_sum fun a _ => (hy a).mul_const (K a b)
  simp only [scalarTriple, ← Finset.sum_add_distrib, ← mul_add]
  exact HasDerivAt.fun_sum fun b _ => (hz b).fun_mul ((dx b).fun_mul (dy b))

variable [Fintype V]

/-- The actual Fréchet first variation is the sum of the three insertions. -/
theorem scalar_first_variation (r i : V) (K : D → D → ℝ) (X Y : V → D → ℝ) :
    fderiv ℝ (scalar r i K) X Y =
      scalarTriple K (X r) (X r) (Y i) +
        (scalarTriple K (Y r) (X r) (X i) + scalarTriple K (X r) (Y r) (X i)) := by
  let z (s : ℝ) := X + s • Y
  have dz : HasDerivAt z Y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add X
  have hz : z 0 = X := by simp [z]
  have h (j : V) (a : D) : HasDerivAt (fun s => z s j a) (Y j a) 0 :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp dz j) a
  have d := ((scalar_smooth r i K).differentiable (by norm_num) X).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 dz hz.symm
  have d' := scalarTriple_deriv K (x := fun s => z s r) (y := fun s => z s r)
    (z := fun s => z s i) (h r) (h r) (h i)
  simp only [hz] at d'
  apply d.unique
  simpa only [Function.comp_def, scalar_eq_triple r i K] using d'

/-- Uniform control of one factor as the weights vary. Both the original
measure and its signed Gaussian variation will satisfy this bound. -/
structure ScalarFactor (B e : ℝ) (x : ℝ → D → ℝ) (x' : D → ℝ) : Prop where
  diff : ∀ a, HasDerivAt (fun s => x s a) (x' a) 0
  size : ∑ a, |x 0 a| ≤ B
  move : ∑ a, |x' a| ≤ B * e

theorem scalarTriple_motion (K : D → D → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    {B e : ℝ} (_hB : 0 ≤ B) (he : 0 ≤ e)
    {M : ℝ → ℝ} {M' : ℝ} (hM : HasDerivAt M M' 0) (h0 : 0 ≤ M 0) (hM' : |M'| ≤ M 0 * e)
    {x y z : ℝ → D → ℝ} {x' y' z' : D → ℝ}
    (hx : ScalarFactor B e x x') (hy : ScalarFactor B e y y') (hz : ScalarFactor B e z z') :
    ∃ d : ℝ, HasDerivAt (fun s => M s * scalarTriple K (x s) (y s) (z s)) d 0 ∧
      |d| ≤ 4 * B^3 * M 0 * e := by
  refine ⟨_,hM.fun_mul (scalarTriple_deriv K hx.diff hy.diff hz.diff),?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (M 0), abs_of_nonneg h0]
  have h₀ := scalarTriple_le K hK _ _ _ hx.size hy.size hz.size
  have hx' := scalarTriple_le K hK _ _ _ hx.move hy.size hz.size
  have hy' := scalarTriple_le K hK _ _ _ hx.size hy.move hz.size
  have hz' := scalarTriple_le K hK _ _ _ hx.size hy.size hz.move
  refine (add_le_add (mul_le_mul hM' h₀ (abs_nonneg _) (mul_nonneg h0 he))
      (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add hz' ((abs_add_le _ _).trans (add_le_add hx' hy')))) h0)).trans_eq ?_
  ring

omit [Fintype V] in
/-- §4.3 for the scalar energy at fixed reference measures. The output
includes differentiability at the point where the weights are differentiated. -/
theorem scalar_motion (r i : V) (K : D → D → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    {M : ℝ → ℝ} {M' : ℝ} (hM : HasDerivAt M M' 0) (h0 : 0 ≤ M 0) (hM' : |M'| ≤ M 0 * e)
    {X : ℝ → V → D → ℝ} {X' : V → D → ℝ}
    (hx : ∀ j, ScalarFactor B e (fun s => X s j) (X' j)) :
    ∃ d : ℝ, HasDerivAt (fun s => M s * scalar r i K (X s)) d 0 ∧
      |d| ≤ 4 * B^3 * M 0 * e := by
  simp_rw [scalar_eq_triple]
  exact scalarTriple_motion K hK hB he hM h0 hM' (hx r) (hx r) (hx i)

/-- The three insertions have the same motion bound, so the scalar case
of the mixed estimate has no need for the extra square-root term. -/
theorem scalar_mixed_motion (r i : V) (K : D → D → ℝ) (hK : ∀ a b, |K a b| ≤ 1)
    {B e : ℝ} (hB : 0 ≤ B) (he : 0 ≤ e)
    {M : ℝ → ℝ} {M' : ℝ} (hM : HasDerivAt M M' 0) (h0 : 0 ≤ M 0) (hM' : |M'| ≤ M 0 * e)
    {X Y : ℝ → V → D → ℝ} {X' Y' : V → D → ℝ}
    (hx : ∀ j, ScalarFactor B e (fun s => X s j) (X' j))
    (hy : ∀ j, ScalarFactor B e (fun s => Y s j) (Y' j)) :
    ∃ d : ℝ, HasDerivAt (fun s => M s * fderiv ℝ (scalar r i K) (X s) (Y s)) d 0 ∧
      |d| ≤ 12 * B^3 * M 0 * e := by
  obtain ⟨a,da,ha⟩ := scalarTriple_motion K hK hB he hM h0 hM' (hx r) (hx r) (hy i)
  obtain ⟨b,db,hb⟩ := scalarTriple_motion K hK hB he hM h0 hM' (hy r) (hx r) (hx i)
  obtain ⟨c,dc,hc⟩ := scalarTriple_motion K hK hB he hM h0 hM' (hx r) (hy r) (hx i)
  refine ⟨a + (b + c),?_,?_⟩
  · simp_rw [scalar_first_variation, mul_add]
    exact da.fun_add (db.fun_add dc)
  · refine (abs_add_le _ _).trans ((add_le_add ha
      ((abs_add_le _ _).trans (add_le_add hb hc))).trans_eq ?_)
    ring

end Entangled.ContinuousGrid.Reference
