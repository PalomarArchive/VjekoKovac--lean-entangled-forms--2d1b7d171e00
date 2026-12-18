module

public import Entangled.MoveLog
public import Entangled.AtomWeights

/-!
# Size of a bounded star potential in §4.3

There is only one row factor in a product matrix. In a block with b
column variables any one edge pays for the trace, with a factor B^(b−1)
coming from the other column masses. This works also at zero mass.
-/
@[expose] public noncomputable section
namespace Entangled.Spectral
open Matrix Finset

variable {E D T : Type} [Fintype E] [Fintype T] [Fintype D]
    {μ : D → ℝ} {ν : E → D → ℝ} {F : E → D → D → ℝ} {B δ : ℝ}

/-- The product with one row and a separate coordinate per column. -/
def massBlock (μ : D → ℝ) (ν : E → D → ℝ) (F : E → D → D → ℝ) :
    Matrix D (E → D) ℝ :=
  Matrix.of fun x y => Real.sqrt (μ x) * (∏ i, F i x (y i)) * ∏ i, Real.sqrt (ν i (y i))

theorem massBlock_energy [DecidableEq E] (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i y, 0 ≤ ν i y)
    (F : E → D → D → ℝ) :
    energy (massBlock μ ν F) = ∑ x, μ x * ∏ i, ∑ y, F i x y ^ 2 * ν i y := by
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [massBlock, Matrix.of_apply, mul_pow, ← prod_pow, Real.sq_sqrt (hμ x),
    Real.sq_sqrt (hν _ _), prod_mul_distrib, mul_assoc]

omit [Fintype E] in
theorem matrixOf_energy (hμ : ∀ x, 0 ≤ μ x) {ρ : D → ℝ} (hρ : ∀ y, 0 ≤ ρ y)
    (f : D → D → ℝ) :
    energy (Atom.matrixOf μ ρ f) = ∑ x, μ x * ∑ y, f x y ^ 2 * ρ y := by
  simp only [energy, Atom.matrixOf, Matrix.of_apply, mul_pow, Real.sq_sqrt (hμ _),
    Real.sq_sqrt (hρ _), Finset.mul_sum, mul_assoc]

omit [Fintype E] in
private theorem column_bound (hν : ∀ i y, 0 ≤ ν i y) (hc : ∀ i, ∑ y, ν i y ≤ B)
    (hF : ∀ i x y, |F i x y| ≤ 1) (x : D) (i : E) :
    (∑ y, F i x y ^ 2 * ν i y) ≤ B := by
  apply le_trans _ (hc i)
  apply sum_le_sum
  intro y _
  exact mul_le_of_le_one_left (hν i y) (by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF i x y) 2)

theorem massBlock_size [DecidableEq E] (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i y, 0 ≤ ν i y)
    (hb : 0 ≤ B) (hr : ∑ x, μ x ≤ B) (hc : ∀ i, ∑ y, ν i y ≤ B)
    (hF : ∀ i x y, |F i x y| ≤ 1) :
    energy (massBlock μ ν F) ≤ B ^ (Fintype.card E + 1) := by
  rw [massBlock_energy hμ hν, pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
  rw [Finset.sum_mul]
  rw [← card_univ (α := E), ← Finset.prod_const]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
    sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hν i y))
    (fun i _ => column_bound hν hc hF x i)) (hμ x)

/-- A single edge in the block controls the entire Hilbert–Schmidt quantity. -/
theorem massBlock_edge [DecidableEq E] (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i y, 0 ≤ ν i y)
    (hc : ∀ i, ∑ y, ν i y ≤ B) (hF : ∀ i x y, |F i x y| ≤ 1) (i : E) :
    energy (massBlock μ ν F) ≤ B ^ (Fintype.card E - 1) *
      energy (Atom.matrixOf μ (ν i) (F i)) := by
  rw [massBlock_energy hμ hν, matrixOf_energy hμ (hν i), Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), mul_left_comm (B ^ _), mul_comm (B ^ _)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hν i y))) (hμ x)
  exact (prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hν j y))
    (fun j _ => column_bound hν hc hF x j)).trans_eq (by
      rw [prod_const, card_erase_of_mem (mem_univ i), card_univ])

variable [DecidableEq D]

theorem potential_budget {J : Type} [Fintype J] (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (F : Matrix D J ℝ) {W R : ℝ} (hW : energy F ≤ W) (hR : energy F ≤ R) :
    |potential δ F| ≤ (3+2*(1+W)^2) * Real.log (2/δ) * R := by
  have hw := (energy_nonneg _).trans hW
  have hl := Real.log_nonneg ((one_le_div hd).mpr (show δ ≤ 2 by linarith))
  refine (potential_size hd hd' F (B := 1+W) (hW.trans ?_)).trans
    (mul_le_mul_of_nonneg_left hR (by positivity))
  nlinarith [sq_nonneg W]

theorem massBlock_potential [DecidableEq E] (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i y, 0 ≤ ν i y)
    (hb : 0 ≤ B) (hr : ∑ x, μ x ≤ B) (hc : ∀ i, ∑ y, ν i y ≤ B)
    (hF : ∀ i x y, |F i x y| ≤ 1) (i : E) :
    |potential δ (massBlock μ ν F)| ≤
      (3+2*(1+B^(Fintype.card E+1))^2) * Real.log (2/δ) *
        (B^(Fintype.card E-1) * energy (Atom.matrixOf μ (ν i) (F i))) :=
  potential_budget hd hd' _ (massBlock_size hμ hν hb hr hc hF)
    (massBlock_edge hμ hν hc hF i)

/-- The regularized potential of a two-block concatenation is charged
to one edge per block with no dependence on the cell count. -/
theorem massBlock_join_potential [DecidableEq E] [DecidableEq T]
    {η : T → D → ℝ} {G : T → D → D → ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ i y, 0 ≤ ν i y) (hη : ∀ i y, 0 ≤ η i y)
    (hb : 0 ≤ B) (hr : ∑ x, μ x ≤ B) (hc : ∀ i, ∑ y, ν i y ≤ B) (hc' : ∀ j, ∑ y, η j y ≤ B)
    (hF : ∀ i x y, |F i x y| ≤ 1) (hG : ∀ i x y, |G i x y| ≤ 1) (i : E) (j : T) :
    |potential δ (fromCols (massBlock μ ν F) (massBlock μ η G))| ≤
      (3+2*(1+(B^(Fintype.card E+1)+B^(Fintype.card T+1)))^2) * Real.log (2/δ) *
        (B^(Fintype.card E-1) * energy (Atom.matrixOf μ (ν i) (F i)) +
         B^(Fintype.card T-1) * energy (Atom.matrixOf μ (η j) (G j))) := by
  apply potential_budget hd hd'
  · rw [energy_cols]
    exact add_le_add (massBlock_size hμ hν hb hr hc hF) (massBlock_size hμ hη hb hr hc' hG)
  · rw [energy_cols]
    exact add_le_add (massBlock_edge hμ hν hc hF i) (massBlock_edge hμ hη hc' hG j)

end Entangled.Spectral
