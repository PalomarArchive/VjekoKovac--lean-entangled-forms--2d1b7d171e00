module

public import Entangled.PlaneRareEstimate
public import Entangled.PlaneIBPGrowth
public import Entangled.PlaneColumnDom
public import Entangled.PlaneScaleCompact

/-!
# Integrable domination for the distinguished functional

All first and second mass derivatives used in the heat identity
are bounded by one constant times the same transverse-pair envelope.
This includes the row-only ordinary factor over the empty product.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set Column Real

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    {L : Forms V} {P : Set V} {n m : ℕ} (A : RareStar V (Fin (m+2)))
    (D : WindowData G P L n m) {rev : Bool} (fit : A.Fits D rev)
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) {l : ℝ}
    (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hf : ∀ i ∈ A.s, ∀ x y, |A.F i x y| ≤ 1) (β : ℝ)

include fit hn hl hlb hf in
theorem domination :
    ∃ B : ℝ, ∀ t p, 0 < t →
      (D.model A.r β hα (A.functional l)).Dominated (t,p)
        (B * boundedPair n m t (p A.r) (p A.a)) := by
  let K := A.ballSize D
  obtain ⟨c,hc,hu⟩ := PlaneRare.Ψ_bound (Fin (m+2)) (Fin (m+2)) (A.s → Fin (m+2)) l K
  refine ⟨c*K*K+c*K, fun t p ht => D.dominated_of_roots A.r β hα (A.functional l) hn ht p
    (mul_nonneg ?_ (boundedPair_nonneg n m ht _ _)) ?_⟩
  · have hk : 0 ≤ K := zero_le_one.trans (A.ballSize_one D)
    positivity
  intro X f u v hx
  exact A.estimate D fit hα hn hl hlb hf β p ht hc hu v u hx

def growth (hL : Transverse G L) {a : ℝ} (ha : 0 < a) (b : ℝ) (hβ : 0 < β) :
    (D.model A.r β hα (A.functional l)).Growth a b :=
  let hc := A.domination D fit hα hn hl hlb hf β
  (D.model A.r β hα (A.functional l)).growth_pair hL (A.joined_special D fit)
    n m hn ha b hβ hc.choose hc.choose_spec

end Entangled.ContinuousGrid.RareStar
