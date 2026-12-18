module

public import Entangled.MoveEdgeStar
public import Entangled.MovePathCurve

/-!
# Incident blocks on the moving cone curve

The edge order in the graph determines whether to transpose the raw
table. At most one column is exceptional. Its factor is exactly the
moving normalizer divided by the two endpoint weights and by K.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.IncidentBlock

open Set Motion Cone

variable {V E I : Type} [Fintype E] {G : Graph V E} {r : V}
    {m : ℕ} {t τ : ℝ} (A : IncidentBlock G r I)

theorem other_ne_row (j : I) : A.other j ≠ r := by
  unfold other
  split
  · rename_i h
    exact fun he => G.distinct (A.edge j) (h.trans he.symm)
  · exact ‹G.left (A.edge j) ≠ r›

theorem endpoints (j : I) :
    ({G.left (A.edge j), G.right (A.edge j)} : Set V) = {r, A.other j} := by
  unfold other
  split
  · rename_i h
    rw [h]
  · rename_i h
    rw [(A.incident j).resolve_left h, Set.pair_comm]

/-- At most one coordinate carries the measure variation of a fixed
vertex, by graph simplicity and the distinctness of the block edges. -/
theorem other_injective : Function.Injective A.other := by
  intro i j h
  apply A.edge.injective
  apply G.simple
  exact (A.endpoints i).trans ((congrArg (fun v => ({r,v} : Set V)) h).trans (A.endpoints j).symm)

open Classical in
/-- The oriented real table before changing the endpoint weights. -/
def raw (U : E → Fin (m+1) × Fin (m+1) → ℂ) (j : I) (x y : Fin (m+2)) : ℝ :=
  if G.left (A.edge j) = r then (shiftInput U (A.edge j) (x,y)).re
  else (shiftInput U (A.edge j) (y,x)).re

theorem raw_bound {U : E → Fin (m+1) × Fin (m+1) → ℂ} (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (j : I) (x y : Fin (m+2)) : |A.raw U j x y| ≤ 1 := by
  unfold raw
  split <;> exact (Complex.abs_re_le_norm _).trans (shiftInput_bound hU _ _)

open Classical in
/-- The distinguished column, absent if this block omits the edge. -/
def mark (e : E) : Option I :=
  if h : ∃ j, A.edge j = e then some h.choose else none

theorem mark_eq_some (e : E) (j : I) : A.mark e = some j ↔ A.edge j = e := by
  unfold mark
  split
  · rename_i h
    rw [Option.some.injEq, ← A.edge.injective.eq_iff, h.choose_spec, eq_comm]
  · rename_i h
    exact iff_of_false (by simp) (fun hj => h ⟨j,hj⟩)

variable [DecidableEq V] [DecidableEq I] (e : E)
    (U : E → Fin (m+1) × Fin (m+1) → ℂ) (n : ℕ) (p : V → ℝ)
    (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) (hU : ∀ i x, ‖U i x‖ ≤ 1)
    (h : Regular n τ (shiftEnvelope U e) t (p (G.left e)) (p (G.right e)))
    (d : Velocity t)

/-- The marked factor works for either orientation of the distinguished
edge. All unmarked columns retain their original values. -/
theorem kernel_coneCurve (j : I) (x y : Fin (m+2)) :
    let W := coneCurve n (G.distinct e) p ht hτ (shiftEnvelope_bounds hU e) h d
    A.kernel (coneWeights G e U n p ht hτ hU) (4/τ^2) j x y =
      A.raw U j x y * (if A.mark e = some j then
        W.M 0 / (W.w 0 r x * W.w 0 (A.other j) y) / (4/τ^2) else 1) := by
  intro W
  let C := coneWeights G e U n p ht hτ hU
  have hm : W.M 0 = C.mass := coneCurve_mass G e U n p ht hτ hU h d
  have hl (a) : W.w 0 (G.left e) a = C.left a := by
    simp only [W, C, coneCurve, ite_true, weightAlong, zero_mul, add_zero, zero_smul,
      coneWeights, endpoint]
  have hr (a) : W.w 0 (G.right e) a = C.right a := by
    simp only [W, C, coneCurve, ite_eq_right (G.distinct e).symm, ite_true, weightAlong,
      zero_mul, add_zero, zero_smul, coneWeights, endpoint]
  by_cases hj : A.edge j = e
  · rw [ite_eq_left ((A.mark_eq_some e j).mpr hj)]
    have he (a b) : C.boundedAt (4/τ^2) e a b =
        (shiftInput U e (a,b)).re * (C.mass / (C.left a * C.right b) / (4/τ^2)) := by
      simp only [ShiftWeights.boundedAt, ShiftWeights.F, Atom.change, ite_true, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_div_assoc]
    by_cases hrow : G.left (A.edge j) = r
    · simp only [kernel, raw, other, ite_eq_left hrow]
      rw [hj] at hrow ⊢
      rw [← hrow, hm, hl, hr]
      exact he _ _
    · have hrow' := (A.incident j).resolve_left hrow
      simp only [kernel, raw, other, ite_eq_right hrow, Function.swap]
      rw [hj] at hrow' ⊢
      rw [← hrow', hm, hr, hl, mul_comm (C.right x)]
      exact he _ _
  · rw [ite_eq_right (mt (A.mark_eq_some e j).mp hj), mul_one]
    unfold kernel raw
    split <;> simp only [Function.swap, ShiftWeights.boundedAt, ShiftWeights.F, Atom.change,
      ite_eq_right hj, mul_one]

end Entangled.ContinuousGrid.IncidentBlock
