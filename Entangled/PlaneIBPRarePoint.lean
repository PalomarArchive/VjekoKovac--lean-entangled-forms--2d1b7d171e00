module

public import Entangled.PlaneIBPRareEdge
public import Entangled.PlaneRareWeighted
public import Entangled.PlaneRowAssign

/-!
# Pointwise comparison for the assigned single-edge energies

At the original time and shift the Gaussian Hessians in the spectral
inequality agree exactly with the auxiliary costs. In particular the
exceptional column is charged at the normalized scale K⁻¹.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.RareStar
open Matrix Spectral Set Column WindowData Finset

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ}
    (A : RareStar V (Fin (m+2))) (D : WindowData G P L n m)
    {rev : Bool} (fit : A.Fits D rev) [DecidableEq V]
    {α : V → ℝ} (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    {δ l M : ℝ} (u : Parameter V)

include fit

theorem assigned_special (δ : ℝ) :
    let t := positiveScale u.1
    let p := center L u.2.2 + u.2.1
    let R := (D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)
    let U := A.reweight (D.data (t,p))
    D.assignedCost A.r hα δ A.a u =
      exceptionalCost δ D.K (U.S (R.mass t p)) (R.Z t p A.a) := by
  intro t p R U
  have ht := positiveScale_pos u.1
  have hm : R.mass t p = (D.weights u).massAt α := D.data_mass hα ht p
  have hk : D.assignedKernel A.r u A.a = (A.specialBlock D fit).kernel (D.weights u) D.K () :=
    (A.special_other D fit) ▸ D.assignedKernel_eq A.r u (A.specialBlock D fit) ()
  have he : D.assignedMatrices A.r α u A.a = D.K⁻¹ • U.S (R.mass t p) := by
    unfold assignedMatrices U
    rw [hk, hm, A.S_path D fit ht p]
    exact A.special_scaled D fit u _
  simp only [assignedCost, edgeHessian, he]
  rfl

variable (hf : ∀ i ∈ A.s, ∃ U : IncidentBlock G A.r Unit,
    U.other () = i ∧ A.F i = U.raw D.U ())

include hf

theorem assigned_ordinary (δ : ℝ) :
    let t := positiveScale u.1
    let p := center L u.2.2 + u.2.1
    let R := (D.data (t,p)).reference n α (fun i => zero_lt_one.trans_le (hα i).1)
    let U := A.reweight (D.data (t,p))
    (∑ i ∈ A.s, D.assignedCost A.r hα δ i u) =
      edgeCost δ (U.edges (R.mass t p)) A.s (R.Z t p) := by
  intro t p R U
  have ht := positiveScale_pos u.1
  have hm : R.mass t p = (D.weights u).massAt α := D.data_mass hα ht p
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨B,hb,hf⟩ := hf i hi
  have hk : D.assignedKernel A.r u i = A.F i := by
    rw [hf, ← A.ordinary_kernel D fit i hi B hb u, ← hb]
    exact D.assignedKernel_eq A.r u B ()
  have he : D.assignedMatrices A.r α u i = U.edges (R.mass t p) i := by
    unfold assignedMatrices
    rw [hk, hm]
    rfl
  simp only [assignedCost, edgeHessian, he]
  rfl

variable [Fintype V]

theorem comparison_assigned (hn : 0 < n) (hl : 0 < l) (hlb : l * (4^8)^2 ≤ 1/4)
    (hd : 0 < δ) (hdk : δ * D.K ^ 4 ≤ 1) (hd' : δ ≤ 1/2) (hM : 1 ≤ M) (β : ℝ) :
    let Q := D.originalQ A.r hα (A.functional l) β u
    let B := D.assignedCost A.r hα δ;
    -((A.ordinaryCost (4^8) (2 * (4^8)^2) M l + 16 * A.s.card * (4 * (1 + 2 * (4^8)^2))) *
      (B A.a u + ∑ i ∈ A.s, B i u)) ≤ Q A.a A.a - M * pairCost A.a A.s Q := by
  intro Q B
  unfold B
  rw [A.assigned_special D fit hα u δ, A.assigned_ordinary D fit hα u hf δ]
  exact A.comparison_weighted D fit hα (positiveScale_pos u.1) (center L u.2.2 + u.2.1)
    hn hl hlb (A.raw_bound D hf) hd hdk hd' hM

end Entangled.ContinuousGrid.RareStar
