module

public import Entangled.PlaneRegularCell

/-!
# Smooth profiles before applying the cone map

View the normalizer, all endpoint weights and the Gaussian parameters
as independent variables. The first variation differentiates only the
mass variable in the functional. A later derivative of the profile
may act on any of the variables, including the weights.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.WeightData

variable {V : Type} [Fintype V] {m : ℕ} (n : ℕ) (α : V → ℝ) (hα : ∀ i, 0 < α i)
    (E : WeightData V (Fin (m+2)) → (V → Fin (m+2) → ℝ) → ℝ)

def energy (y : WeightData V (Fin (m+2)) × (ℝ × (V → ℝ))) : ℝ :=
  y.1.1 * E y.1 ((y.1.reference n α hα).mass y.2.1 y.2.2)

variable [DecidableEq V]

def current (i : V) (y : WeightData V (Fin (m+2)) × (ℝ × (V → ℝ))) : ℝ :=
  y.1.1 * (y.1.reference n α hα).A (E y.1) y.2.1 y.2.2 i

variable {W : WeightData V (Fin (m+2))} {t : ℝ} (hW : 0 < W.1) (ht : 0 < t)
    (p : V → ℝ)
    (hE : ContDiffAt ℝ 2 (Function.uncurry E) (W, (W.reference n α hα).mass t p))

include hW ht hE

omit [DecidableEq V] in
theorem energy_C1 : ContDiffAt ℝ 1 (energy n α hα E) (W,t,p) :=
  ContDiffAt.mul (f := fun y => y.1.1) (by fun_prop)
    ((hE.of_le (m := 1) (by norm_num)).comp (W,t,p)
      (contDiffAt_fst.prodMk (mass_C1 n α hα hW ht p)))

theorem current_C1 (i : V) : ContDiffAt ℝ 1 (current n α hα E i) (W,t,p) := by
  let X := WeightData V (Fin (m+2)) × (ℝ × (V → ℝ))
  let μ (y : X) := (y.1.reference n α hα).mass y.2.1 y.2.2
  have hd : ContDiffAt ℝ 1 (fun y : X => fderiv ℝ (E y.1) (μ y)) (W,t,p) :=
    ContDiffAt.fderiv (f := fun y : X => E y.1)
      (hE.comp ((W,t,p), μ (W,t,p)) (f := fun x => (x.1.1,x.2)) (by fun_prop))
      (mass_C1 n α hα hW ht p) (by norm_num)
  exact ContDiffAt.mul (f := fun y : X => y.1.1) (by fun_prop)
    (ContDiffAt.mul (f := fun y : X => y.2.1) (by fun_prop)
      (hd.clm_apply (first_C1 n α hα hW ht p i)))

end Entangled.ContinuousGrid.WeightData
