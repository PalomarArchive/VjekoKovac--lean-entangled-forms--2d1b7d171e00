module

public import Entangled.PlaneGridHeat
public import Entangled.PlaneIBPScalar
public import Entangled.PlaneRegularMotion
public import Entangled.PlaneRowScalar

/-!
# Scalar heat estimate and the one-edge row square

This closes the scalar case of the centre-plane calculation for the
actual cone weights. It applies to every fixed bounded input table in
either orientation. In the graph argument it is used on ordinary edges.
The normalizer and shifts are included in the original window law.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WindowData
open Set Motion Transport MeasureTheory Finset Filter
open scoped ENNReal Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} {L : Forms V} {P : Set V} {n m : ℕ} {D : WindowData G P L n m}
    {r : V} {β a b t A C : ℝ} {α : V → ℝ} {hα : ∀ i, α i ∈ Icc (1:ℝ) 2}
    {F : Functional V m}

variable [Nonempty E]
    (S : E → Finset (Fin (m+1) × Fin (m+1)))
    (hτ : D.τ = areas n m S D.e / (2 * Finset.univ.sup' Finset.univ_nonempty (areas n m S)))
    (hm : ∀ i, areas n m S D.e ≤ areas n m S i)
    (hn : 0 < n) (hS : ∀ i x, x ∉ S i → D.U i x = 0)
    (hL : Transverse G L) (ha : 0 < a) (hab : a ≤ b) (hβ : 0 < β)

include hτ hm hn hS hL ha hab hβ


theorem scalar_heat (hα : ∀ i, α i ∈ Icc (1:ℝ) 2) (f : E) (rev : Bool) :
    let r := if rev then G.right f else G.left f
    let i := if rev then G.left f else G.right f
    let T := D.model r β hα (fun _ => Reference.scalar r i (D.scalarKernel f rev))
    Column.Budget (scaledBase V a b) T.r (fun _ => T.vel) T.weightedQ
      (scalarCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S)) := by
  intro r i T
  have hj : Joined G r i := scalar_joined G f rev
  have hu := zero_le_one.trans (Reference.velocityCost_one L)
  have hc := D.scalarKernel_bound f rev
  let K := D.scalarKernel f rev
  exact grid_heat S hτ hm hn hS hL ha hab hβ
    (D.scalar_admissible β hα K hj)
    (D.scalar_growth β hα K hL hj hn ha b hβ hc
      (D.scalarKernel_left f rev) (D.scalarKernel_right f rev))
    (D.scalar_motion β hα K hj hc hβ.le) (by positivity) (by positivity)
    (fun _ ht => D.scalar_endpoint_model β hα S hτ hm hn hS hL f rev ht)
    (scalar_total_le G L n m S hβ)

/-- The normalized row mask at variance 2t² gives the extra factor 1/2
after the row is squared. The scalar Hessian contributes a factor two. -/
theorem scalar_test (f : E) (rev : Bool)
    (hr : (if rev then G.right f else G.left f) ∈ P) :
    let r := if rev then G.right f else G.left f
    let i := if rev then G.left f else G.right f
    (∫⁻ u, ENNReal.ofReal (∑ y, (D.graph u).μ i y *
      (∑ x, (D.graph u).μ r x * (D.graph u).σ r x * D.scalarKernel f rev x y)^2)
      ∂D.law a b β) ≤
      ENNReal.ofReal (scalarCoeff G L * (1+β)^2 * restrictedCost 2 (areas n m S) / 2) := by
  intro r i
  have hi : r ≠ i := by
    cases rev
    · exact G.distinct f
    · exact (G.distinct f).symm
  exact D.scalar_row_budget ha hβ hr hi (D.scalarKernel f rev)
    (scalar_heat S hτ hm hn hS hL ha hab hβ (D := D) (rowVariance_mem r) f rev)

end Entangled.ContinuousGrid.WindowData
