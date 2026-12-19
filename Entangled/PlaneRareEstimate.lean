module

public import Entangled.PlaneRareCompose
public import Entangled.PlaneRegularJet
public import Entangled.PlaneColumnProduct
public import Entangled.PlaneRareRaw
public import Entangled.PlaneJet

/-!
# Resolvent derivatives have the decay of a transverse pair

At positive scale the normalizing radius ρ is the square root of the
total enlarged mass over the two nonexterior endpoint cell sets. Use
the exceptional edge for both factors of decay. This gives bounds
uniform over the centres even if the ordinary block is empty.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set Column Real
open scoped Matrix.Norms.Elementwise

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (A : RareStar V (Fin (m+2)))
    (D : WindowData G P L n m) {rev : Bool} (fit : A.Fits D rev)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) {t l c : ℝ}
    (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1)
    (β : ℝ)

/-- Only the soft majorant used for integrability depends on this
radius. It does not enter the final constants of the inequality. -/
def ballSize :=
  max 1 (max (16 * D.K * rootCost D.τ ^ 2) (productSize A.s (rootCost D.τ)))

omit [Fintype V] [DecidableEq V] in
theorem ballSize_one : 1 ≤ A.ballSize D := le_max_left _ _

include fit hn hl hlb hf in
theorem estimate (p : V → ℝ) (ht : 0 < t)
    (hc : 0 ≤ c)
    (hu : PlaneRare.Uniform (Fin (m+2)) (Fin (m+2)) (A.s → Fin (m+2)) l (A.ballSize D) c)
    (Y Z : V → Fin (m+2) → ℝ)
    (hx : let T := D.model A.r β hα (A.functional l)
          let X := (T.R (t,p)).mass t p
          Roots n m t p (rootCost D.τ) (fun s u => X + s • Y + u • Z)) :
    let T := D.model A.r β hα (A.functional l)
    let X := (T.R (t,p)).mass t p
    let B := A.ballSize D
    let e := (c*B*B + c*B) * boundedPair n m t (p A.r) (p A.a)
    |fderiv ℝ (T.E (t,p)) X Z| ≤ e ∧
    |fderiv ℝ (fderiv ℝ (T.E (t,p))) X Y Z| ≤ e := by
  intro T X B e
  let R := A.reweight (D.data (t,p))
  let ρ := √(boundedPair n m t (p A.r) (p A.a))
  have hp := boundedPair_pos n m hn ht (p A.r) (p A.a)
  have hr : 0 < ρ := sqrt_pos.mpr hp
  have hr' : ρ ≤ B := (sqrt_le_one.mpr (boundedPair_le_one n m ht _ _)).trans (A.ballSize_one D)
  have hk : 0 ≤ D.K := by unfold WindowData.K; positivity
  have hs : Jet (fun s u => R.S (X + s • Y + u • Z)) (B * ρ) := by
    refine (edge_jet n m p ht A.r A.a X Y Z R.U hk (A.reweighted_bound D fit ht p)
      (A.reweighted_left D fit t p) (A.reweighted_right D fit t p) (rootCost_nonneg _) hx).mono ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hr.le
  have hC : Jet (fun s u => R.C (X + s • Y + u • Z)) B := by
    refine (product_jet_noedge ht (rootCost_nonneg _) (X := fun s u => X + s • Y + u • Z)
      (F := fun j : A.s => A.F j) hx (fun j => hf j j.property)
      A.r (fun j : A.s => j.val)).mono ?_
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hs' : small l (R.S X) := small_of_op (A.op D fit hα ht p β (l := l) hn) hl.le hlb
  have hd := R.smooth ht (D.model_mass_pos A.r β hα (A.functional l) hn ht p) hs'
  have he := PlaneRare.compose hc hr hr' hu R.S R.C X Y Z hs' hd hs hC
  rw [show ρ^2 = boundedPair n m t (p A.r) (p A.a) from Real.sq_sqrt hp.le] at he
  exact he

end Entangled.ContinuousGrid.RareStar
