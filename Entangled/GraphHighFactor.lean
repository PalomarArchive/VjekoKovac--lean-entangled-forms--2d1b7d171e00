module

public import Entangled.GraphHighMeasure
public import Entangled.AtomTriangleExterior

/-!
# The two row energies of the high-mode estimate

The first square uses every edge at r. The second uses every edge
at t and retains precisely one absolute distinguished factor when
this edge joins r to a vertex outside the triangle. Both identities
are finite sums valid with zero cell masses.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.High
open Matrix Finset Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (G : Graph V E) (μ σ : V → D → ℝ) (F : E → D × D → ℝ) {r s t : V} {e : E}

omit [Fintype V] [Fintype D] in
theorem outside_weight (hr : touch G r e) (hs : ¬ touch G s e)
    (t : V) (x : V → D) (y a b : D) :
    (if decide (¬ touch G t e) then
      |edgeVal G F (update (update (update x r y) r a) s b) e| else 1) =
      |incident G F r s t x a e| := by
  by_cases ht : touch G t e
  · simp [ht,incident]
  simp [hr,hs,ht,incident,val_away G F _ s _ e hs]

omit [Fintype V] in
theorem cycle (r s t : V) : ρ μ t r s = ρ μ r s t := by
  funext i z
  simp only [ρ, or_comm, or_left_comm]

theorem left_cycle (r s t v : V) : leftMass μ t r s v = leftMass μ r s t v := by
  funext x
  rw [leftMass, leftMass, cycle]

variable [Nonempty D] [DecidableEq D]

theorem starA_eq (hμ : ∀ i x, 0 ≤ μ i x)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Modes.starA
      (fun u : (V → D) × D => leftMass μ r s t r u.1 * ρ μ r s t r u.2)
      (fun u => block G σ F r s t r u.1 u.2) (mat G μ F s r) (mat G μ F r t) =
      outer G μ σ F r (fun _ => 1) := by
  rw [outer_block G μ σ F hμ hrs hrt hst r]
  simp only [Modes.starA, Spectral.energy, one_mul]

theorem starC_eq (hμ : ∀ i x, 0 ≤ μ i x)
    (hr : touch G r e) (hs : ¬ touch G s e)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Modes.starC
      (fun u : (V → D) × D => leftMass μ r s t r u.1 * ρ μ r s t r u.2)
      (fun u a => |incident G F r s t u.1 a e|)
      (fun u => block G σ F t r s r u.1 u.2) (mat G μ F s t) (mat G μ F r t) =
      outer G μ σ F t (fun x => if decide (¬ touch G t e) then |edgeVal G F x e| else 1) := by
  rw [outer_block G μ σ F hμ hrt.symm hst.symm hrs r, Modes.starC, mat_flip G μ F hst,
    left_cycle μ r s t r, cycle μ r s t]
  refine sum_congr rfl fun u _ => congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [outside_weight G F hr hs, block, diagV, diagonal_transpose]

end Entangled.Atom.Triangle.High
