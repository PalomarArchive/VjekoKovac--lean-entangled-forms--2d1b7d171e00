module

public import Entangled.PlaneStarSum
public import Entangled.PlaneVertexCost

/-!
# Second vertex estimate of §2.3 on the Gaussian grid

Take any nonempty family of distinct incident edges at a selected vertex.
If it contains the least-area edge, put that edge first and apply resolvent
recovery. Otherwise a single arm uses the scalar functional, and two or
more arms use the off-diagonal block of the logarithmic Hessian.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set MeasureTheory Finset Spectral Matrix
open scoped ENNReal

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

variable {I : Type} [Fintype I] [DecidableEq I] (hr : r ∈ P) (A : IncidentBlock G r I)

include hr

theorem single_arm_test (i : I) (ho : A.edge i ≠ D.e) (hs : ∀ j, j = i) :
    (∫⁻ u, ENNReal.ofReal (D.starSquare A u) ∂D.law a b β) ≤
      ENNReal.ofReal (scalarCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S) / 2) := by
  simp_rw [starSquare, rowSum_single _ _ _ _ i hs, D.arm_raw A _ i ho]
  by_cases hi : G.left (A.edge i) = r
  · have h := D.scalar_test S hτ hm hn hS hL ha hab hβ (A.edge i) false (by simpa [hi] using hr)
    simp only [Bool.false_eq_true, ite_false, hi, scalarKernel] at h
    simpa only [IncidentBlock.other, IncidentBlock.raw, ite_eq_left hi] using h
  · have hj := (A.incident i).resolve_left hi
    have h := D.scalar_test S hτ hm hn hS hL ha hab hβ (A.edge i) true (by simpa [hj] using hr)
    simp only [ite_true, hj, scalarKernel] at h
    simpa only [IncidentBlock.other, IncidentBlock.raw, ite_eq_right hi] using h

/-- Uniform H_r bound with original graph kernels and the normalized mask. -/
theorem vertex_test (i : I) :
    (∫⁻ u, ENNReal.ofReal (D.starSquare A u) ∂D.law a b β) ≤
      ENNReal.ofReal (vertexCoeff G L * (1+β)^4 * restrictedCost 5 (areas n m S)) := by
  obtain ⟨hs,hp,he⟩ := D.vertex_cost S hτ hm hβ
  by_cases h : ∃ k, A.edge k = D.e
  · obtain ⟨k,hk⟩ := h
    have hrev : ∃ rev, r = D.pathRow rev := by
      have ht := A.incident k
      rw [hk] at ht
      exact ht.elim (fun h => ⟨false,h.symm⟩) (fun h => ⟨true,h.symm⟩)
    obtain ⟨rev,rfl⟩ := hrev
    simp_rw [D.starSquare_exceptional rev A k hk]
    exact (D.exceptional_test S hτ hm hn hS hL ha hab hβ rev (A.rest k)
      (A.rest_unmarked k D.e hk) hr).trans (ENNReal.ofReal_le_ofReal he)
  have ho : ∀ j, A.edge j ≠ D.e := fun j hj => h ⟨j,hj⟩
  by_cases hj : ∃ j, j ≠ i
  · obtain ⟨j,hj⟩ := hj
    simp_rw [D.starSquare_bounded A i ho]
    exact (D.bounded_pair_test S hτ hm hn hS hL ha hab hβ hr (A.single i) (A.rest i)
      () ⟨j,hj⟩ (A.rest_disjoint i)).trans (ENNReal.ofReal_le_ofReal hp)
  exact (D.single_arm_test S hτ hm hn hS hL ha hab hβ hr A i (ho i)
    (fun j => Classical.byContradiction fun hne => hj ⟨j,hne⟩)).trans (ENNReal.ofReal_le_ofReal hs)

end Entangled.ContinuousGrid.WindowData
