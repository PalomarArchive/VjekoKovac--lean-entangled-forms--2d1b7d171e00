module

public import Entangled.GraphCharge
public import Entangled.GraphPair
public import Entangled.GeneralKernels

/-!
# The shifted Gaussian graph estimate

Both configurations in the selection dichotomy use one constant,
chosen before the selected set, mesh, supports, tables and window.
The exponents in the real restricted estimate are 4 and 5.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Atom.Triangle Finset
open scoped ENNReal

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

namespace WindowData

def graphCoeff (G : Graph V E) (L : Forms V) :=
  max (pairCoeff G L) (incidentCoeff G L + shortCoeff V (armsCoeff G L))

theorem graphCoeff_nonneg (G : Graph V E) (L : Forms V) : 0 ≤ graphCoeff G L :=
  le_max_of_le_left (pairCoeff_nonneg G L)

variable {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} (D : WindowData G P L n m)
    {β a b : ℝ}
variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ

/-- All selected pairs and all selected triangles, with the original
modulus inside the parameter integral. -/
theorem graph_tests :
    D.VertexTests a b β (ENNReal.ofReal ((1+β)^(4:ℝ)) *
      (ENNReal.ofReal (graphCoeff G L) * ENNReal.ofReal (restrictedCost 5 (areas n m S)))) := by
  have hp := D.fifth_nonneg S hτ hm
  have hpow : (1+β)^(4:ℝ) = (1+β)^4 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1+β) 4
  have hc {C : ℝ} (h : C ≤ graphCoeff G L) :
      ENNReal.ofReal (C * (1+β)^4 * restrictedCost 5 (areas n m S)) ≤
        ENNReal.ofReal ((1+β)^(4:ℝ)) * (ENNReal.ofReal (graphCoeff G L) *
          ENNReal.ofReal (restrictedCost 5 (areas n m S))) := by
    rw [hpow, ← ENNReal.ofReal_mul (graphCoeff_nonneg G L),
      ← ENNReal.ofReal_mul (by positivity), mul_left_comm, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) hp)
  constructor
  · intro r hr s hs hne hns
    exact (D.pair_test S hτ hm hn hS hL ha hab hβ hr hs hne hns).trans (hc (le_max_left _ _))
  intro r hr s hs t ht hrs hrt hst hj hk hl
  rcases reorder G P D.e hr hs ht hrs hrt hst hj hk hl with he |
    ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz,h₁,h₂,h₃,he,ho⟩
  · exact (D.exterior_test S hτ hm hn hS hL ha hab hβ hr hs ht hrs hrt hst hj hk hl he).trans
      (hc (le_max_of_le_right (le_add_of_nonneg_left (incidentCoeff_nonneg G L))))
  exact (D.incident_test S hτ hm hn hS hL ha hab hβ hx hy hz hxy hxz hyz h₁ h₂ h₃ he ho).trans
    (hc (le_max_right _ _))

end WindowData

theorem real_graph_windows [Nonempty E] (G : Graph V E) (L : Forms V)
    (ht : Transverse G L) (P : Set V) (hp : Selected G P) :
    RealWindows G P L 4 (WindowData.graphCoeff G L) 5 := by
  apply realWindows_of_vertex_tests hp
  intro n j hn m S _ D hS hm hτ β hβ a b ha hab
  exact D.graph_tests S hτ hm hn hS ht ha hab (zero_lt_one.trans hβ)

theorem gaussian_bound (G : Graph V E) (L : Forms V) (ht : Transverse G L) :
    GaussianBound G L := by
  let : Nonempty E := Fintype.card_pos_iff.mp (lt_of_lt_of_le (Nat.zero_lt_succ 1) G.many)
  exact ⟨4, WindowData.graphCoeff G L, 5, by norm_num, WindowData.graphCoeff_nonneg G L,
    by norm_num, real_graph_windows G L ht⟩

end Entangled.ContinuousGrid
