module

public import Entangled.PlaneRareModel
public import Entangled.MovePathWindow

/-!
# Absolute endpoint control of the resolvent heat model

The energy is nonnegative because the smallness threshold gives a
positive quadratic form. The remaining endpoint is precisely the
one projected in §4.3.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set MeasureTheory Finset
open scoped ENNReal

variable {V E : Type} [Fintype E] [DecidableEq V] {G : Graph V E} {L : Forms V}
    {P : Set V} {n m : ℕ} (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)
    {rev : Bool} (fit : A.Fits D rev) (β : ℝ)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) {l : ℝ}
    (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)
    [Nonempty E]
    (B : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m B D.e / (2 * univ.sup' univ_nonempty (areas n m B)))
    (hm : ∀ i, areas n m B D.e ≤ areas n m B i)

include fit hn hl hlb hf hτ hm in
theorem endpoint (hB : ∀ i x, x ∉ B i → D.U i x = 0)
    (hL : Transverse G L) {t : ℝ} (ht : 0 < t) :
    (D.model A.r β hα (A.functional l)).Endpoint t
      (ENNReal.ofReal (((4:ℝ)^8) ^ A.s.card * (2 * 4^8)) *
        (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m B)))) := by
  intro u
  have he := D.resolvent_endpoint B hτ hm hn hB hL hl.le hlb rev ht (t • u) α hα
    (fun j : A.s => j.val) (fun j : A.s => A.F j) (fun j => hf j j.property)
  rw [Fintype.card_coe] at he
  refine le_trans (lintegral_mono fun z => le_of_eq ?_) he
  let p := center L z + t • u
  let W := coneWeights G D.e D.U n p ht D.cutoff D.unit
  let R := (D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)
  have hM : R.mass t p = W.massAt α := D.data_mass hα ht p
  have ho : opSq (W.pathOp rev (W.massAt α))ᵀ ((4^8)^2) :=
    (pathOp_estimates G D.e D.U n p ht D.cutoff D.unit hn hα rev).2
  have hc : A.C (W.massAt α) = massBlock
      (W.massAt α (if rev then G.right D.e else G.left D.e))
      (fun j : A.s => W.massAt α j) (fun j : A.s => A.F j) := by
    rw [C, fit.row]
  have hp := (energy_nonneg _).trans (rare_nonneg hl.le hlb ho (A.C (W.massAt α)))
  change ENNReal.ofReal |W.mass * rarePotential l
    ((A.reweight (D.data (t,p))).S (R.mass t p)) (A.C (R.mass t p))| = _
  rw [hM, A.S_path D fit ht p, abs_of_nonneg (mul_nonneg W.mass_pos.le hp),
    ShiftWeights.pathOp_massAt, hc]

end Entangled.ContinuousGrid.RareStar
