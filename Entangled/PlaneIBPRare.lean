module

public import Entangled.PlaneIBPRarePoint
public import Entangled.PlaneRowIntegral

/-!
# Absorbing the mixed Hessians in the resolvent heat inequality

The auxiliary one-edge logarithmic estimates are charged once for
each ordinary column and once for the distinguished column. This
works also for the empty family of ordinary columns.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Matrix Spectral Set Column Finset MeasureTheory

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (D : WindowData G P L n m) {a b β M B l δ : ℝ} {α : V → ℝ}

theorem rare_row_bound (hn : 0 < n) (ha : 0 < a) (hβ : 0 < β)
    (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (A : RareStar V (Fin (m+2))) {rev : Bool} (fit : A.Fits D rev)
    (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∃ U : IncidentBlock G A.r Unit,
      U.other () = i ∧ A.F i = U.raw D.U ())
    (hd : 0 < δ) (hdk : δ * D.K ^ 4 ≤ 1) (hd' : δ ≤ 1/2) (hB : 0 ≤ B)
    (haux : ∀ U : IncidentBlock G A.r Unit, Diagonal (D.law a b β) (D.columnCost U α δ) B)
    (hheat : Budget (D.law a b β) A.r (fun _ => (D.model A.r β hα (A.functional l)).vel)
      (D.originalQ A.r hα (A.functional l) β) M) :
    let N := 4 * (Reference.velocityCost L * (1+β))
    let C := A.ordinaryCost (4^8) (2 * (4^8)^2) N l + 16 * A.s.card * (4 * (1 + 2 * (4^8)^2))
    Diagonal (D.law a b β) (fun u => D.originalQ A.r hα (A.functional l) β u A.r A.r)
      (2 * (M + C/2 * (B + A.s.card * B))) := by
  intro N C
  have hv := Reference.velocityCost_one L
  have hv' := zero_le_one.trans hv
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le hv (le_add_of_nonneg_right hβ.le))
  have hN' := zero_le_one.trans hN
  have hc : 0 ≤ C := by unfold C RareStar.ordinaryCost; positivity
  have h := A.admissible D fit hα β hn hl hlb
  have hs : A.s ⊆ univ.erase A.r :=
    fun i hi => mem_erase.mpr ⟨A.ordinary_ne_row hi, mem_univ i⟩
  have hp (u : Parameter V) :=
    D.model_mass_pos A.r β hα (A.functional l) hn (positiveScale_pos u.1) (center L u.2.2 + u.2.1)
  have ho (u : Parameter V) := small_of_op
    (A.op D fit hα (positiveScale_pos u.1) (center L u.2.2 + u.2.1) β (l := l) hn)
    hl.le hlb
  refine hheat.rare_row (D.assignedCost A.r hα δ) (D.assignedCost_bound A.r hα hB haux)
    (D.originalQ_aesm ha b hβ h A.r A.r) (ae_of_all _ (D.originalQ_nonneg h))
    (ae_of_all _ fun _ i j => D.velocityBound A.r β hα (A.functional l) i j hβ.le)
    (by positivity) hc A.ha hs A.ar ?_ ?_ ?_
  · exact ae_of_all _ fun u j _ =>
      (A.reweight (D.data (basePoint L u))).symmetric (positiveScale_pos u.1) (hp u) (ho u) j A.a
  · exact ae_of_all _ fun u _ _ hi hj hne hz =>
      (A.reweight (D.data (basePoint L u))).Q_support (positiveScale_pos u.1)
        (hp u) (ho u) hi hj hne hz
  · exact ae_of_all _ fun u => A.comparison_assigned D fit hα u hf hn hl hlb hd hdk hd' hN β

end Entangled.ContinuousGrid.WindowData
