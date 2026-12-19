module

public import Entangled.PlaneRareModel
public import Entangled.PlaneRegularMotion

/-!
# Support and normalization of the distinguished factor

The bound by K is for local domination on finite windows. It is
independent of the number of cells. The sharp motion bound uses the
Schur estimates instead.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Set

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)
    {rev : Bool} (fit : A.Fits D rev) [DecidableEq V]

include fit

theorem reweighted_left (t : ℝ) (p : V → ℝ) (y : Fin (m+2)) :
    (A.reweight (D.data (t,p))).U 0 y = 0 := by
  have he : A.U 0 y = 0 := (fit.raw _ _).trans (D.scalarKernel_left D.e rev y)
  simp only [reweight, he, zero_mul]

theorem reweighted_right (t : ℝ) (p : V → ℝ) (x : Fin (m+2)) :
    (A.reweight (D.data (t,p))).U x 0 = 0 := by
  have he : A.U x 0 = 0 := (fit.raw _ _).trans (D.scalarKernel_right D.e rev x)
  simp only [reweight, he, zero_mul]

theorem reweighted_bound {t : ℝ} (ht : 0 < t) (p : V → ℝ) (x y : Fin (m+2)) :
    |(A.reweight (D.data (t,p))).U x y| ≤ D.K := by
  let W := D.data (t,p)
  have hlo (i : V) (z : Fin (m+2)) : D.τ/2 ≤ W.2 i z :=
    (coneData_weight_bounds n (G.left D.e) (G.right D.e) ht p D.cutoff
      (shiftEnvelope_bounds D.unit D.e) i z).1
  have hm : W.1 ≤ 1 := (normal_bounds n (Ioc_subset_Icc_self D.cutoff)
    (shiftEnvelope_bounds D.unit D.e) ht _ _).2
  have hk := D.cutoff.1
  have hw := (half_pos hk).trans_le (hlo A.r x)
  have hu := (half_pos hk).trans_le (hlo A.a y)
  have ha : |A.U x y| ≤ 1 := by rw [fit.raw]; exact D.scalarKernel_bound _ _ _ _
  have hp := div_pos (show 0 < W.1 from D.data_pos ht p) (mul_pos hw hu)
  change |A.U x y * (W.1 / (W.2 A.r x * W.2 A.a y))| ≤ _
  rw [abs_mul, abs_of_pos hp]
  refine (mul_le_of_le_one_left hp.le ha).trans ((div_le_div₀ zero_le_one hm
    (mul_pos (half_pos hk) (half_pos hk))
    (mul_le_mul (hlo A.r x) (hlo A.a y) (half_pos hk).le hw.le)).trans_eq ?_)
  unfold WindowData.K
  field_simp
  norm_num

end Entangled.ContinuousGrid.RareStar
