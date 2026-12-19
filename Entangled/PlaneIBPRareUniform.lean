module

public import Entangled.PlaneIBPRare
public import Entangled.PlaneStars
public import Entangled.PlaneResolvent
public import Entangled.PlaneScaleRare

/-!
# Uniform diagonal estimate for the actual resolvent

The auxiliary logarithmic test uses δ = (2K)⁻⁴. In particular δ K⁴
is uniformly bounded. All constants in the final estimate are
independent of the cells, the time window and the variance profile.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Column MeasureTheory Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {β a b l : ℝ} {α : V → ℝ}
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

theorem rare_row_uniform (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (A : RareStar V (Fin (m+2))) {rev : Bool} (fit : A.Fits D rev)
    (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∃ U : IncidentBlock G A.r Unit,
      U.other () = i ∧ A.F i = U.raw D.U ()) :
    Diagonal (D.law a b β) (fun u => D.originalQ A.r hα (A.functional l) β u A.r A.r)
      (rareRowCoeff G L * (1+β)^4 * areas n m S D.e * D.H^3 * l⁻¹) := by
  have hd := D.tailDelta_bounds
  have hdk : D.tailDelta * D.K ^ 4 ≤ 1 := by
    have hk := D.K_ge_two
    rw [tailDelta, ← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (by positivity) (by linarith only [hk]) 4)
  have haux := D.auxiliary_bound (r := A.r) S hτ hm hn hS hL ha hab hβ hα hd.1 hd.2
  have hspecial := haux (A.specialBlock D fit)
  have hB := (integral_nonneg_of_ae hspecial.nonneg).trans hspecial.bound
  have hheat := D.rare_heat_law S hτ hm hn hS hL ha hab hβ hα A fit hl hlb (A.raw_bound D hf)
  have hr := D.rare_row_bound hn ha hβ hα A fit hl hlb hf hd.1 hdk hd.2 hB haux hheat
  exact ⟨hr.nonneg, hr.integrable, hr.bound.trans (D.rare_row_coeff_bound S hτ hm hβ hl hlb A.s)⟩

end Entangled.ContinuousGrid.WindowData
