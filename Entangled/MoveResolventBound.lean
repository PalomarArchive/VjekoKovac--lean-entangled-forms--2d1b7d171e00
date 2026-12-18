module

public import Entangled.MoveResolventVariation
public import Entangled.MoveAxis

/-!
# Resolvent variation bounds for §4.3

The dual normal equation sums the alternating paths algebraically.
Its derivative and the dual insertion give the two logarithmic
weight estimates with constants independent of the entry cutoff K.
An inserted direction need not have a uniform pointwise bound.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral.MoveDual
open Matrix Finset Entangled.Motion

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {L M N e B l : ℝ} {S : Matrix I J ℝ} {C : Matrix I K ℝ}

omit [DecidableEq I] in
private theorem moment (a : Axis I L e) (i : I) : a.r i ^ 2 * |a.z i| ≤ a.ρ i := by
  rcases le_total |a.z i| 1 with h|h
  · exact (mul_le_of_le_one_right (sq_nonneg _) h).trans (a.major i)
  · exact (mul_le_mul_of_nonneg_left (show |a.z i| ≤ a.z i ^ 2 by
      nlinarith [sq_abs (a.z i)]) (sq_nonneg _)).trans (a.moment i)

omit [DecidableEq K] in
private theorem pair (a : Axis I L e) (c : Axis K N e) {P Q : Matrix I K ℝ}
    (hB : 0 ≤ B)
    (hp : ∀ i k, |P i k| ≤ B * (a.r i * c.r k))
    (hq : ∀ i k, |Q i k| ≤ B * (a.r i * c.r k))
    {h : I → ℝ} (hh : ∀ i, |h i| ≤ a.u i)
    {d : I → K → ℝ} (hd : ∀ i k, (a.r i ^ 2 * c.r k ^ 2) * |d i k| ≤ a.ρ i * c.ρ k)
    {Y : Matrix I K ℝ} (hy : ∀ i k, Y i k = P i k * d i k) :
    |hsDot Y (diagonal h * Q)| ≤ B ^ 2 * (L * e) * N := by
  have ha := a.hB
  have he := a.he
  rw [hsDot_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have htotal : (∑ i, ∑ k, B^2 * (a.u i * a.ρ i) * c.ρ k) ≤ B^2 * (L * e) * N := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_le_mul (mul_le_mul_of_nonneg_left a.cost (sq_nonneg _)) c.size
      (sum_nonneg fun k _ => c.nonneg k) (by positivity)
  refine le_trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)) htotal
  rw [hy, diagonal_mul, abs_mul, abs_mul, abs_mul]
  have hi := a.hr i
  have hk := c.hr k
  calc
    _ ≤ (B * (a.r i * c.r k) * |d i k|) * (a.u i * (B * (a.r i * c.r k))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hp i k) (abs_nonneg _))
        (mul_le_mul (hh i) (hq i k) (abs_nonneg _) (a.hu i)) (by positivity) (by positivity)
    _ = (B^2 * a.u i) * (a.r i ^ 2 * c.r k ^ 2 * |d i k|) := by ring
    _ ≤ (B^2 * a.u i) * (a.ρ i * c.ρ k) :=
      mul_le_mul_of_nonneg_left (hd i k) (mul_nonneg (sq_nonneg _) (a.hu i))
    _ = _ := by ring

omit [DecidableEq K] in
private theorem plain (a : Axis I L e) (c : Axis K N e) {P Q : Matrix I K ℝ}
    (hB : 0 ≤ B)
    (hp : ∀ i k, |P i k| ≤ B * (a.r i * c.r k))
    (hq : ∀ i k, |Q i k| ≤ B * (a.r i * c.r k))
    {h : I → ℝ} (hh : ∀ i, |h i| ≤ a.u i) :
    |hsDot P (diagonal h * Q)| ≤ B ^ 2 * (L * e) * N := by
  refine pair a c hB hp hq hh (d := fun _ _ => 1) ?_ (by simp)
  intro i k
  simpa only [abs_one, mul_one] using
    (mul_le_mul (a.major i) (c.major k) (sq_nonneg _) (a.nonneg i))

omit [DecidableEq K] in
private theorem row (a : Axis I L e) (c : Axis K N e) {P : Matrix I K ℝ}
    (hB : 0 ≤ B) (hp : ∀ i k, |P i k| ≤ B * (a.r i * c.r k))
    {h : I → ℝ} (hh : ∀ i, |h i| ≤ a.u i) :
    |hsDot (diagonal a.z * P) (diagonal h * P)| ≤ B ^ 2 * (L * e) * N := by
  refine pair a c hB hp hp hh (d := fun i _ => a.z i) ?_ (by simp [diagonal_mul,mul_comm])
  intro i k
  rw [mul_right_comm]
  exact mul_le_mul (moment a i) (c.major k) (sq_nonneg _) (a.nonneg i)

omit [DecidableEq K] in
private theorem row' (a : Axis I L e) (c : Axis K N e) {P : Matrix I K ℝ}
    (hB : 0 ≤ B) (hp : ∀ i k, |P i k| ≤ B * (a.r i * c.r k))
    {h : I → ℝ} (hh : ∀ i, |h i| ≤ a.u i) :
    |hsDot P (diagonal (h * a.z) * P)| ≤ B ^ 2 * (L * e) * N := by
  convert row a c hB hp hh using 2
  rw [hsDot_left, diagonal_transpose, ← Matrix.mul_assoc,
    diagonal_mul_diagonal, mul_comm h a.z]; rfl

private theorem column (a : Axis I L e) (c : Axis K N e) {P : Matrix I K ℝ}
    (hB : 0 ≤ B) (hp : ∀ i k, |P i k| ≤ B * (a.r i * c.r k))
    {h : I → ℝ} (hh : ∀ i, |h i| ≤ a.u i) :
    |hsDot (P * diagonal c.z) (diagonal h * P)| ≤ B ^ 2 * (L * e) * N := by
  refine pair a c hB hp hp hh (d := fun _ k => c.z k) ?_ (by simp [mul_diagonal])
  intro i k
  rw [mul_assoc]
  exact mul_le_mul (a.major i) (moment c k) (by positivity) (a.nonneg i)

omit [DecidableEq K] in
private theorem hd_normal (l : ℝ) (S : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ)
    (P Q : Matrix J K ℝ) :
    hsDot P (normal l S α β * Q) = hsDot P (diagonal β * Q) -
      l * hsDot (S * P) (diagonal α * (S * Q)) := by
  rw [normal, Matrix.sub_mul, Matrix.smul_mul, hsDot_sub', hsDot_smul',
    hsDot_left S P, Matrix.mul_assoc, Matrix.mul_assoc]

omit [DecidableEq K] in
private theorem hd_insert (l : ℝ) (S : Matrix I J ℝ) (α : I → ℝ) (β : J → ℝ)
    (P Q : Matrix J K ℝ) :
    hsDot P (insertion l S α β * Q) = hsDot P (diagonal β * Q) +
      l * hsDot (S * P) (diagonal α * (S * Q)) := by
  rw [insertion, Matrix.add_mul, Matrix.smul_mul, hsDot_add', hsDot_smul',
    hsDot_left S P, Matrix.mul_assoc, Matrix.mul_assoc]

def cost (l B L M N : ℝ) := B ^ 2 * (M + l * L) * N

variable (a : Axis I L e) (b : Axis J M e) (c : Axis K N e)
    (hB : 0 ≤ B) (hl : 0 ≤ l)
    (hp : MovePath l S C a.z b.z a.r b.r c.r B)
    {α : I → ℝ} {β : J → ℝ}
    (hα : ∀ i, |α i| ≤ a.u i) (hβ : ∀ j, |β j| ≤ b.u j)
include hB hl hp hα hβ

omit [DecidableEq K] in
theorem velocity_bound :
    |velocity l S C α β| ≤ cost l B L M N * e := by
  unfold velocity
  dsimp only
  rw [abs_neg, hd_normal]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hl]
  exact (add_le_add (plain b c hB hp.W hp.W hβ)
    (mul_le_mul_of_nonneg_left (plain a c hB hp.SW hp.SW hα) hl)).trans_eq (by unfold cost; ring)

theorem mixed_bound :
    |mixedVelocity l S C α β a.z b.z c.z| ≤ 6 * cost l B L M N * e := by
  let W := optimizer l S C
  let V := moveDual l S C a.z b.z
  have h0 := plain b c hB hp.dW hp.W hβ
  have h1 := row b c hB hp.W hβ
  have h2 := plain a c hB hp.SdW hp.SW hα
  have h3 := row' a c hB hp.SW hα
  have h4 := row' b c hB hp.W hβ
  have h5 := column a c hB hp.SW hα
  have h6 := column b c hB hp.W hβ
  have h7 : |hsDot V (diagonal β * W)| ≤ 2 * (B ^ 2 * (M * e) * N) := by
    rw [← sub_add_cancel V (diagonal b.z * W), hsDot_add]
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add h0 h1).trans_eq (by ring)
  change |hsDot W (insertion l S (α * a.z) (β * b.z) * W) -
    2 * hsDot V (normal l S α β * W) - hsDot (W * diagonal c.z) (normal l S α β * W)| ≤ _
  rw [hd_insert, hd_normal, hd_normal, ← Matrix.mul_assoc S W]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left (abs_sub _ _)
    (by norm_num : (0:ℝ) ≤ 2))) le_rfl).trans ?_
  simp only [abs_mul, abs_of_nonneg hl]
  have h8 : 0 ≤ B ^ 2 * (L * e) * N := by
    have := a.hB
    have := a.he
    have := c.hB
    positivity
  have ha := mul_le_mul_of_nonneg_left h3 hl
  have hb := mul_le_mul_of_nonneg_left h2 hl
  have hc := mul_le_mul_of_nonneg_left h5 hl
  have hd := mul_nonneg hl h8
  unfold cost W V at *
  linarith only [ha,hb,hc,hd,h4,h6,h7]

end Entangled.Spectral.MoveDual
