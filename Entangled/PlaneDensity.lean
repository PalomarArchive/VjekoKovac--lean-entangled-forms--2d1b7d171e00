module

public import Entangled.Heat

/-!
# Shift density at unit scale

Writing the shift as y = t • u fixes the density of u for all t > 0.
The variance in each coordinate of u is β.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid

variable {V : Type} [Fintype V]

def shiftDensity (β : ℝ) (u : V → ℝ) : ℝ := ∏ i, Heat.g β (u i)

theorem shiftDensity_eq (β : ℝ) (u : V → ℝ) :
    shiftDensity β u = Heat.density β 1 u := by
  simp [shiftDensity, Heat.density]

end Entangled.ContinuousGrid
