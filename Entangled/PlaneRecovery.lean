module

public import Entangled.PlaneIBPRareUniform
public import Entangled.PlaneScaleRecovery
public import Entangled.PlaneRemainder

/-!
# The unscaled distinguished edge

Use the diagonal estimate at all nodes of the interpolation rule.
Only the interpolation remainder uses the scaled edge. All ordinary
arms may be absent, and the distinguished edge can have either orientation.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter Spectral Column
open scoped ENNReal

/-- Upper endpoint for the Chebyshev nodes, independent of all grid data. -/
def recoveryLimit : ℝ := 1 / (4 * (4^8)^2)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r : V} {β a b δ l : ℝ} {α : V → ℝ}
variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

variable {I : Type} [Fintype I] [DecidableEq I]
    (rev : Bool) (F : IncidentBlock G (D.pathRow rev) I) (ho : F.mark D.e = none)

include ho in
theorem switched_rare (hl : 0 < l) (hl' : l ≤ recoveryLimit) :
    Diagonal (D.law a b β) (D.switchedQ (D.pathRow rev) (fun u X =>
      rarePotential l ((D.weights u).pathOp rev X) (F.heatOp (D.weights u) D.K X)))
        ((rareRowCoeff G L * (1+β)^4 * areas n m S D.e) * D.H^3 * l⁻¹) := by
  have hb : l * (4^8)^2 ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hl' (by positivity)).trans (by norm_num [recoveryLimit])
  have hs := D.rare_row_uniform S hτ hm hn hS hL ha hab hβ (rowVariance_mem (D.asRare rev F ho).r)
    (D.asRare rev F ho) (D.asRare_fits rev F ho) hl hb (D.asRare_ordinary rev F ho)
  simp_rw [D.originalQ_switch, D.asRare_functional rev F ho] at hs
  exact hs

include ho in
/-- Second test of §2.3 for every star containing the distinguished edge. -/
theorem exceptional_test (hr : D.pathRow rev ∈ P) :
    (∫⁻ u, ENNReal.ofReal (D.exceptionalSquare rev F u) ∂D.law a b β) ≤
      ENNReal.ofReal (recoveryCoeff G L recoveryLimit * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  have hn₀ : 0 ≤ areas n m S D.e := by unfold areas; positivity
  have h₁ := rareRowCoeff_nonneg G L
  have h₂ := logCoeff_nonneg G L
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (D.recovery_coeff_bound S hτ hm hβ recoveryLimit))
  refine D.exceptional_row rev hn hr (D.H_ge_one S hτ)
    (by norm_num [recoveryLimit]) (by norm_num [recoveryLimit]) (by norm_num [recoveryLimit])
    F (by positivity) (by positivity) (fun _ => D.switched_rare S hτ hm hn hS hL ha hab hβ rev F ho)
    (D.tail_row S hτ hm hn hS hL ha hab hβ rev (D.asRare rev F ho) (D.asRare_fits rev F ho))

end Entangled.ContinuousGrid.WindowData
