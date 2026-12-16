module

public import Entangled.ContinuousReduction
public import Entangled.Orientation

/-!
# Continuous two-edge estimates on bounded continuous inputs

The selected leaves are the first endpoints. The constant may depend on
the graph, linear forms, selection, and seminorm bound but is uniform in
the family of kernels and both edge functions.
-/

@[expose] public noncomputable section
namespace Entangled
open MeasureTheory Set

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

def LeafBound (G : Graph V E) (L : Forms V) (P : Set V) (e f : E) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ φ : Family V, Admissible P φ → Controlled φ (Fintype.card V + 3) B →
  ∀ F : E → Plane → ℂ, (∀ g, Continuous (F g)) →
    (∀ g, ∃ M : ℝ, ∀ x, ‖F g x‖ ≤ M) → (∀ g, MemLp (F g) 2 volume) →
      continuousCost G L φ F (Ioi 0) ≤
        ENNReal.ofReal C * (eLpNorm (F e) 2 volume * eLpNorm (F f) 2 volume)

end Entangled
