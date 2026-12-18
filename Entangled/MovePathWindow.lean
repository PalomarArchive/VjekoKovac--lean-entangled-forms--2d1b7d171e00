module

public import Entangled.MoveEdgeWindow
public import Entangled.MovePathSize
public import Entangled.MoveLogSize

/-!
# The resolvent endpoint on the finite window

The auxiliary columns are arbitrary finite products of bounded kernels,
including the empty product. The outside factor is uniform in the mesh,
the shifts, the weights, the chosen edge and its orientation.
-/

@[expose] public noncomputable section
namespace Entangled.Spectral
open Finset Matrix

variable {J D : Type} [Fintype J] {μ : D → ℝ} {ν : J → D → ℝ}
    {F : J → D → D → ℝ} {B : ℝ}

theorem massBlock_path_entry (μ : D → ℝ) (ν : J → D → ℝ)
    (hF : ∀ j x y, |F j x y| ≤ 1) (x : D) (y : J → D) :
    |massBlock μ ν F x y| ≤ Real.sqrt (μ x) * ∏ j, Real.sqrt (ν j (y j)) := by
  simp only [massBlock, Matrix.of_apply, abs_mul, Finset.abs_prod,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hF j x _)))
    (prod_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem massBlock_path_row [Fintype D] [DecidableEq J] (hμ : ∀ x, 0 ≤ μ x)
    (hν : ∀ j y, 0 ≤ ν j y) (hc : ∀ j, ∑ y, ν j y ≤ B)
    (hF : ∀ j x y, |F j x y| ≤ 1) (x : D) :
    rowSq (massBlock μ ν F) x ≤ B ^ Fintype.card J * μ x := by
  have ha : (∑ y : J → D, (∏ j, Real.sqrt (ν j (y j))) ^ 2) ≤ B ^ Fintype.card J := by
    simp only [← prod_pow, Real.sq_sqrt (hν _ _)]
    rw [← Fintype.prod_sum, ← card_univ (α := J), ← Finset.prod_const]
    exact prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => hν j y) fun j _ => hc j
  have h := rowSq_from_mass _ _ _ ha (massBlock_path_entry μ ν hF) x
  rwa [Real.sq_sqrt (hμ x)] at h

end Entangled.Spectral

namespace Entangled.ContinuousGrid.WindowData
open MeasureTheory Set Spectral Matrix
open scoped ENNReal

variable {V E J : Type} [Fintype E] [Nonempty E] [Fintype J] [DecidableEq J]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)

include hτ hm in
/-- Fixed scale endpoint for either choice of the central vertex.
The column labels v and kernels F specify the other arms of the star. -/
theorem resolvent_endpoint (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) {l : ℝ} (hl : 0 ≤ l) (hlb : l * (4^8)^2 ≤ 1/4)
    (rev : Bool) {t : ℝ} (ht : 0 < t) (y α : V → ℝ) (hα : ∀ i, α i ∈ Icc (1:ℝ) 2)
    (v : J → V) (F : J → Fin (m+2) → Fin (m+2) → ℝ) (hF : ∀ j x y, |F j x y| ≤ 1) :
    (∫⁻ z, let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
           let i := if rev then G.right D.e else G.left D.e
           let C := massBlock (W.massAt α i) (fun j => W.massAt α (v j)) F
           ENNReal.ofReal (W.mass *
             rarePotential l (if rev then (W.pathMatrix α)ᵀ else W.pathMatrix α) C)) ≤
      ENNReal.ofReal (((4:ℝ)^8) ^ Fintype.card J * (2 * 4^8)) *
        (allEdgeBudget G L * ENNReal.ofReal (restrictedCost 2 (areas n m S))) := by
  let i := if rev then G.right D.e else G.left D.e
  let C := fun z : Plane =>
    let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
    massBlock (W.massAt α i) (fun j => W.massAt α (v j)) F
  refine (path_size_bound G D.e D.U n ht D.cutoff D.unit hα hn hl hlb
    (by positivity : 0 < ((4:ℝ)^8) ^ Fintype.card J) L hL y S hS rev C ?_).trans ?_
  · intro z x
    let W := coneWeights G D.e D.U n (center L z + y) ht D.cutoff D.unit
    exact massBlock_path_row (W.massAt_nonneg hα ht i)
      (fun j => W.massAt_nonneg hα ht (v j))
      (fun j => cone_massAt_total G D.e D.U n _ ht D.cutoff D.unit hα (v j)) hF x
  · refine mul_le_mul_right (le_trans ?_ (D.edge_cost_le S hτ hm D.e)) _
    have hj : jac G L D.e ≤ edgeBudget G L D.e D.e := le_add_left le_rfl
    have hc : 1 ≤ axisCost D.τ := ENNReal.one_le_ofReal.mpr (by
      have hh := D.H_ge_one S hτ
      unfold H at hh
      linarith)
    exact mul_le_mul_left (hj.trans (le_mul_of_one_le_right' (one_le_pow₀ hc))) _

end Entangled.ContinuousGrid.WindowData
