module

public import Entangled.PlaneRegular
public import Entangled.PlaneRegularGaussian

/-!
# Joint cell arrays in weight, scale and centre variables

The two maps below use the joint parameter space in the heat identity.
When differentiating with respect to the scale or centres alone,
the first factor can be held fixed.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
namespace WeightData
variable {V : Type} [Fintype V] {m : ℕ} (n : ℕ) (α : V → ℝ) (hα : ∀ i, 0 < α i)
    {W : WeightData V (Fin (m+2))} {t : ℝ}

theorem mass_C1 (hW : 0 < W.1) (ht : 0 < t) (p : V → ℝ) :
    ContDiffAt ℝ 1 (fun y : WeightData V (Fin (m+2)) × (ℝ × (V → ℝ)) =>
      (y.1.reference n α hα).mass y.2.1 y.2.2) (W,t,p) := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun a => ?_
  have hi := hα i
  unfold Reference.mass reference Reference.grid
  dsimp only
  exact ContDiffAt.mul (by fun_prop (disch := exact hW.ne'))
    ((cellMass_C1 n m a (z := (α i*t^2,p i)) (by dsimp; positivity)).comp (W,t,p)
      (f := fun y => (α i * y.2.1 ^ 2, y.2.2 i)) (by fun_prop))

theorem first_C1 [DecidableEq V] (hW : 0 < W.1) (ht : 0 < t) (p : V → ℝ) (i : V) :
    ContDiffAt ℝ 1 (fun y : WeightData V (Fin (m+2)) × (ℝ × (V → ℝ)) =>
      (y.1.reference n α hα).first y.2.1 y.2.2 i) (W,t,p) := by
  refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun a => ?_
  by_cases hj : j = i
  · subst j
    simp only [Reference.first, reference, Reference.grid, ite_true]
    have hi := hα i
    exact ContDiffAt.mul (by fun_prop (disch := exact hW.ne'))
      ((cellFirst_C1 n m a (z := (α i*t^2,p i)) (by dsimp; positivity)).comp (W,t,p)
        (f := fun y => (α i * y.2.1 ^ 2, y.2.2 i)) (by fun_prop))
  simp only [Reference.first, ite_eq_right hj]
  exact contDiffAt_const

end WeightData
end Entangled.ContinuousGrid
