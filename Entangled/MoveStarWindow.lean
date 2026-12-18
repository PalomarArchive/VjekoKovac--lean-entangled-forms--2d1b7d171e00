module

public import Entangled.MoveStarError
public import Entangled.MoveScalarRegular
public import Entangled.MoveScalarWindow

/-!
# Uniform integral of the trace-log errors after absorption

A single family of estimates covers one block, two blocks, and their
transposes. We allow all shifts and all scaled velocity fields. The
null sets in the definition of the error do not affect the integral.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set MeasureTheory Motion
open scoped ENNReal

variable {V E I J : Type} [Fintype E] [DecidableEq V] [Fintype I] [Fintype J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {α : V → ℝ} {r : V} {δ H k : ℝ}

abbrev LogFamily (I J : Type) [Fintype I] [Fintype J] (H : ℝ) :=
  ∀ (t : ℝ) (p : V → ℝ) (ht : 0 < t)
    (h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)))
    (d : Velocity t), Test (coneCurve n (G.distinct D.e) p ht D.cutoff
      (shiftEnvelope_bounds D.unit D.e) h d) I J H

def rowFamily (T : D.LogFamily I J H) : D.LogFamily J I H :=
  fun t p ht h d => (T t p ht h d).flip

variable [DecidableEq I] [DecidableEq J] (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (A : IncidentBlock G r I) (B : IncidentBlock G r J)

/-- Select one column for insertion, with none representing absence. -/
def starFamily (q : Option I) :
    D.LogFamily (Fin (m+2)) (I → Fin (m+2)) (starLimit I) :=
  fun _ p ht h d =>
    ⟨_, _, _, _, A.moving D.e D.U n p ht D.cutoff D.unit hα h d q,
      A.moving_within D.e D.U n p ht D.cutoff D.unit hα h d q⟩

/-- Select the column of the varied vertex separately in each block. -/
def joinFamily (q : Option I) (q' : Option J) :
    D.LogFamily (Fin (m+2)) ((I → Fin (m+2)) ⊕ (J → Fin (m+2))) (starLimit I + starLimit J) :=
  fun _ p ht h d =>
    ⟨_, _, _, _, (A.moving D.e D.U n p ht D.cutoff D.unit hα h d q).join
        (B.moving D.e D.U n p ht D.cutoff D.unit hα h d q'),
      (A.moving_within D.e D.U n p ht D.cutoff D.unit hα h d q).join
        (B.moving_within D.e D.U n p ht D.cutoff D.unit hα h d q')⟩

open Classical in
def logError (T : D.LogFamily I J H) (δ k t : ℝ) (p : V → ℝ) (v : 0 < t → Velocity t) : ℝ≥0∞ :=
  if ht : 0 < t then
    if h : Regular n D.τ (shiftEnvelope D.U D.e) t (p (G.left D.e)) (p (G.right D.e)) then
      (T t p ht h (v ht)).error δ k
    else 0
  else 0

/-- The supremum over shifts is inside the scale integral. For the
row direction use rowFamily applied to starFamily or joinFamily. -/
theorem log_cone_errors_sup [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (T : D.LogFamily I J H)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hk : 0 ≤ k)
    (v : ∀ t : ℝ, (V → ℝ) → Plane → 0 < t → Velocity t) :
    (∫⁻ t in Ioi (0:ℝ), (⨆ y : V → ℝ, ∫⁻ z,
      D.logError T δ k t (center L z + y) (v t y z)) * ENNReal.ofReal t⁻¹) ≤
      ENNReal.ofReal (logCost H δ k) *
        (8 * (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S)))) := by
  refine le_trans ?_ (mul_le_mul_right (D.motion_cost_le S hτ hm) _)
  refine integrate_motion_sup G L hL D.e n hn S D.U D.unit hS D.cutoff
    (fun _ y => y) (fun t y z => D.logError T δ k t (center L z + y) (v t y z)) _ ?_
  have hu := shiftEnvelope_bounds D.unit D.e
  filter_upwards [regular_shift_ae G L hL D.e n D.cutoff hu,
    ae_restrict_mem measurableSet_Ioi] with t hs ht y
  filter_upwards [hs y] with z hz
  have ht' : 0 < t := ht
  rw [logError, dite_eq_left ht', dite_eq_left hz]
  exact ((T t _ ht' hz (v t y z ht')).error_le hd hd' hk).trans
    (mul_le_mul_right (cone_motion n (G.distinct D.e) _ ht' D.cutoff hu hz _) _)

end Entangled.ContinuousGrid.WindowData
