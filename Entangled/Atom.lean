module

public import Entangled.Common

/-!
# A finite local graph form

The same finite alphabet can contain both a child digit and a finer
cell index. The individual measures can have zero atoms.
-/

@[expose] public noncomputable section
namespace Entangled.Atom

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]

def total (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → ℂ) (F : E → D × D → ℂ) : ℂ :=
  ∑ x : V → D, (∏ i, ((μ i (x i) : ℂ) * σ i (x i))) *
    ∏ e, F e (x (G.left e), x (G.right e))

end Entangled.Atom
