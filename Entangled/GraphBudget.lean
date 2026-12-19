module

public import Entangled.GraphShort
public import Entangled.GraphScale

/-!
# The cost of the high and low spectral terms

The two high-mode squares have the same integrated bound Q. The
auxiliary term is needed only if the third edge is ordinary.
When the third edge is distinguished, the Schur estimate removes
this term. We may include the same nonnegative upper bound in both cases.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Atom.Triangle Finset Matrix Spectral
open scoped ENNReal

def highCost (M A Q C : ℝ) :=
  (4 * A + 6 * M * Q + (4 * M + 2) * M * Q) + (4 * Q + M * (64 * M * C))

theorem highCost_nonneg {M A Q C : ℝ} (hm : 0 ≤ M) (ha : 0 ≤ A) (hq : 0 ≤ Q) (hc : 0 ≤ C) :
    0 ≤ highCost M A Q C := by unfold highCost; positivity

section
open Modes
variable {Ω X H J : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]
    {K M δ t A Q C U : ℝ} {μ : Measure Ω}
    (d : Ω → TriangleData X X X H J K M) (b : ∀ x, Incidence (d x) t)

theorem high_majorant (hm : 0 ≤ M) (hd : 0 < δ)
    (h₁ : Majorant μ (fun x => rowHessian δ (fromCols (d x).F
      (attach (lifted (d x).mass (b x).U) (d x).J)) (b x).D) (A * U))
    (h₂ : Column.Diagonal μ (fun x => starA (d x).mass (b x).x (d x).F (b x).z) (Q * U))
    (h₃ : Column.Diagonal μ (fun x => starC (d x).mass (b x).w
      (Function.uncurry (d x).W) (d x).J (b x).z) (Q * U))
    (h₄ : Majorant μ (fun x => (d x).sc.cost δ (d x).Zᵀ (d x).Jᵀ) (C * U)) :
    Majorant μ (fun x => (b x).budget δ) (highCost M A Q C * U) := by
  have ha := Majorant.of_diagonal h₂
  have hc := Majorant.of_diagonal h₃
  have hmain := ((h₁.mul (by norm_num : (0:ℝ) ≤ 4)).add
    (ha.mul (by positivity : 0 ≤ 6 * M))).add
      (hc.mul (by positivity : 0 ≤ (4*M+2)*M))
  have hextra := (ha.mul (by norm_num : (0:ℝ) ≤ 4)).add
    ((h₄.mul (by positivity : 0 ≤ 64 * M)).mul hm)
  refine ((hmain.add hextra).mono (b := highCost M A Q C * U) ?_).le ?_
  · unfold highCost
    exact le_of_eq (by ring)
  intro x
  unfold Incidence.budget Incidence.mainCost Incidence.extraCost
  refine add_le_add le_rfl ?_
  split
  · exact le_rfl
  have hs : 0 ≤ starA (d x).mass (b x).x (d x).F (b x).z :=
    sum_nonneg fun u _ => mul_nonneg ((d x).mass_nonneg u) (energy_nonneg _)
  have he : 0 ≤ (d x).sc.cost δ (d x).Zᵀ (d x).Jᵀ :=
    gramHessian_nonneg hd _ _
  positivity

end

namespace WindowData

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {r s t : V} {β a b δ : ℝ}

/-- All logarithmic charges of one spectral band, after estimating δ. -/
def bandCoeff (V : Type) [Fintype V] (C : ℝ) :=
  3 * (1 + cap V (4^8)) * (C * 10^4)

def shortCoeff (V : Type) [Fintype V] (C : ℝ) :=
  32 * cap V (4^8) * (4^8) * bandCoeff V C * ∑' j, Triangle.geom 4 j

theorem cap_pos (V : Type) [Fintype V] : 0 < cap V (4^8) := by unfold cap; positivity

theorem bandCoeff_nonneg (V : Type) [Fintype V] {C : ℝ} (h : 0 ≤ C) :
    0 ≤ bandCoeff V C := by
  have := cap_pos V
  unfold bandCoeff
  positivity

theorem shortCoeff_nonneg (V : Type) [Fintype V] {C : ℝ} (h : 0 ≤ C) :
    0 ≤ shortCoeff V C := by
  have := cap_pos V
  have := bandCoeff_nonneg V h
  have hsum : 0 ≤ ∑' j, Triangle.geom 4 j := tsum_nonneg fun j => by
    unfold Triangle.geom
    positivity
  unfold shortCoeff
  positivity

variable [Nonempty E] (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * univ.sup' univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i) {C : ℝ}

include hτ
omit [DecidableEq V] in
theorem six_loss (hc : 0 ≤ C) (β : ℝ) (j : ℕ) :
    3 * (1 + cap V (4^8)) *
      (C * (1+β)^4 * areas n m S D.e * (D.H + Real.log (2 / D.bandScale j))^4) ≤
      bandCoeff V C * (1+β)^4 * areas n m S D.e * (D.H + j)^4 := by
  have ha := D.area_ge_zero S
  have := cap_pos V
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (D.band_loss (D.H_ge_one S hτ) j) (by positivity)) (by positivity)).trans_eq ?_
  unfold bandCoeff
  ring

include hm in
omit [DecidableEq V] in
theorem short_loss (hc : 0 ≤ C) (β : ℝ) :
    32 * cap V (4^8) * (4^8) *
      (bandCoeff V C * (1+β)^4 * areas n m S D.e) * D.H^4 * ∑' j, Triangle.geom 4 j ≤
      shortCoeff V C * (1+β)^4 * restrictedCost 5 (areas n m S) := by
  have hh := D.H_ge_one S hτ
  have ha := D.area_ge_zero S
  have hp := shortCoeff_nonneg V hc
  rw [D.cost_five_eq S hτ hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (show 4 ≤ (5:ℕ) by decide)) ha)
    (mul_nonneg hp (by positivity)))
  unfold shortCoeff
  exact le_of_eq (by ring)

end WindowData
end Entangled.ContinuousGrid
