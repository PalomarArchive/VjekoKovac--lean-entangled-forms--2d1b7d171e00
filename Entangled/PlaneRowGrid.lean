module

public import Entangled.PlaneRowBase
public import Entangled.MoveEdgeCurve
public import Entangled.MoveTraceStar
public import Entangled.ShiftScalar

/-!
# Signed row measures in the original and changed variances

The odd kernel is minus the centre derivative times t. Its cell
weight at variance 2t² therefore coincides up to sign with the
heat direction at variance t². All other masses, the two weights,
the normalizer and the input table are held fixed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Set Real

variable {V E I J : Type} [Fintype E] {n m : ℕ} {t τ B δ : ℝ} {p : V → ℝ}
    {G : Graph V E} {e : E} {U : E → Fin (m+1) × Fin (m+1) → ℂ}
    {r i : V} {P : Set V}

open Classical in
def rowVariance (r i : V) : ℝ := if i = r then 1 else 2

theorem rowVariance_self (r : V) : rowVariance r r = 1 := by simp [rowVariance]

theorem rowVariance_other (hi : i ≠ r) : rowVariance r i = 2 := by simp [rowVariance, hi]

theorem rowVariance_mem (r i : V) : rowVariance r i ∈ Icc (1:ℝ) 2 := by
  unfold rowVariance
  split <;> norm_num

variable (W : ShiftWeights G e U n t p τ B)

namespace ShiftWeights

open Classical in
/-- The factor on the unchanged reference density. -/
def multiplier (i : V) (x : Fin (m+2)) :=
  (if i = G.left e then W.left x / W.mass else 1) *
  (if i = G.right e then W.right x / W.mass else 1)

theorem multiplier_pos (i : V) (x : Fin (m+2)) : 0 < W.multiplier i x := by
  have hm := W.mass_pos
  have ha := W.left_pos x
  have hb := W.right_pos x
  unfold multiplier
  split_ifs <;> positivity

def rowReference (r : V) :=
  Reference.grid n m W.multiplier (rowVariance r)
    (fun j => zero_lt_one.trans_le (rowVariance_mem r j).1)

theorem massAt_multiplier (α : V → ℝ) (i : V) (x : Fin (m+2)) :
    W.massAt α i x = W.multiplier i x * varianceMass n m α t p i x := by
  unfold massAt Atom.reweight multiplier
  ring

theorem μ_multiplier (i : V) (x : Fin (m+2)) :
    W.μ i x = W.multiplier i x * shiftMass n m t (p i) x := by
  unfold μ Atom.reweight multiplier shiftReference
  ring

theorem rowReference_mass (r : V) :
    (W.rowReference r).mass t p = W.massAt (rowVariance r) :=
  funext fun i => funext fun x => (W.massAt_multiplier _ i x).symm

theorem massAt_other (hi : i ≠ r) : W.massAt (rowVariance r) i = W.μ i := by
  funext x
  rw [W.massAt_multiplier, W.μ_multiplier, varianceMass, rowVariance_other hi, shiftMass_cell]

theorem switch (ht : 0 < t) (hr : r ∈ P) :
    RowSwitch (W.μ r) (W.massAt (rowVariance r) r) (shiftMask n m P t (p r) r)
      ((W.rowReference r).Z t p r) 1 := by
  refine ⟨W.nonneg ht r, W.massAt_nonneg (rowVariance_mem r) ht r, ?_, ?_⟩
  · intro x
    rw [W.massAt_multiplier, W.μ_multiplier, varianceMass, rowVariance_self, one_mul,
      mul_left_comm (√2)]
    exact mul_le_mul_of_nonneg_left (shiftMass_comparison n m ht _ _) (W.multiplier_pos _ _).le
  · intro x
    rw [W.μ_multiplier, W.massAt_multiplier, varianceMass, rowVariance_self, one_mul, mul_assoc,
      shiftMass_mul_mask n m P ht, shiftWeight_cell n m ht _ _ hr]
    change W.multiplier r x * (-t * gaussianCellFirst _ _ _) =
      -1 * (W.multiplier r x * _ * cellDirection (cellMeasure n m x) (rowVariance r r) t (p r))
    have hz := cellDirection_mul (μ := cellMeasure n m x) MeasureTheory.Measure.restrict_le_self
      (show (0:ℝ) < 1 by norm_num) ht (p r)
    rw [one_mul] at hz
    rw [rowVariance_self, neg_mul, ← hz]
    ring

theorem unit_switch (ht : 0 < t) (hr : r ∈ P) :
    RowSwitch (W.μ r) (W.massAt (rowVariance r) r) (unitShiftMask n m P t (p r) r)
      ((W.rowReference r).Z t p r) (√2)⁻¹ := by
  have s := W.switch ht hr
  refine ⟨s.old, s.new, s.dom, fun x => ?_⟩
  rw [unitShiftMask, Nat.cast_ofNat, ← mul_div_assoc, s.signed x]
  ring

/-- An unchanged matrix kernel in the normalized cell basis for the
two variances. -/
theorem same_edge (hi : i ≠ r) (K : Fin (m+2) → Fin (m+2) → ℝ) :
    SameColumns (W.μ r) (W.massAt (rowVariance r) r)
      (Atom.matrixOf (W.μ r) (W.μ i) K)
      (Atom.matrixOf (W.massAt (rowVariance r) r) (W.massAt (rowVariance r) i) K) := by
  rw [W.massAt_other hi]
  exact ⟨Matrix.of fun x y => K x y * √(W.μ i y),
    fun _ _ => mul_assoc _ _ _, fun _ _ => mul_assoc _ _ _⟩

end ShiftWeights

variable [Fintype I]

/-- A product changes in the row alone for every star, even the empty
product in the auxiliary block of the resolvent. -/
theorem ShiftWeights.same_block (v : I → V) (hv : ∀ j, v j ≠ r)
    (F : I → Fin (m+2) → Fin (m+2) → ℝ) :
    SameColumns (W.μ r) (W.massAt (rowVariance r) r)
      (massBlock (W.μ r) (fun j => W.μ (v j)) F)
      (massBlock (W.massAt (rowVariance r) r) (fun j => W.massAt (rowVariance r) (v j)) F) := by
  have he : (fun j => W.massAt (rowVariance r) (v j)) = fun j => W.μ (v j) :=
    funext fun j => W.massAt_other (hv j)
  rw [he]
  refine ⟨Matrix.of fun x y => (∏ j, F j x (y j)) * ∏ j, √(W.μ (v j) (y j)),
    fun x y => ?_, fun x y => ?_⟩ <;> exact mul_assoc _ _ _

namespace IncidentBlock

variable (A : IncidentBlock G r I)

theorem same (K : ℝ) :
    SameColumns (W.μ r) (W.massAt (rowVariance r) r)
      (A.op W (fun _ => 2) K) (A.op W (rowVariance r) K) := by
  rw [op, W.massAt_two]
  exact W.same_block A.other A.other_ne_row (A.kernel W K)

theorem switch_hessian [DecidableEq I] (K : ℝ) (ht : 0 < t) (hr : r ∈ P) (hd : 0 < δ) :
    rowHessian δ (A.op W (fun _ => 2) K) (diagonal (shiftMask n m P t (p r) r)) ≤
      2 * rowHessian δ (A.op W (rowVariance r) K) (diagonal ((W.rowReference r).Z t p r)) := by
  simpa only [one_pow, mul_one] using (W.switch ht hr).hessian (A.same W K) hd

end IncidentBlock
end Entangled.ContinuousGrid
