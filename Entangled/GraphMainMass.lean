module

public import Entangled.GraphIncData
public import Entangled.GraphPairMarginal

/-!
# Projection of the exterior measure in the high-mode estimate

In the chosen decomposition the displaced coordinate is r itself.
It carries probability mass, and every actual exterior coordinate
is unchanged by its insertion. Hence the projection onto the active
columns costs at most one mass bound per deleted variable.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local
open Finset Function

variable {V E X I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype X]
    [Nonempty X] [DecidableEq X] [Fintype I] [DecidableEq I]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e X K B)

theorem inside_marginal (hr : touch G r e) (s t : V) (v : I → V)
    (hv : Injective v) (ha : ∀ i, v i ≠ s ∧ v i ≠ t ∧ v i ≠ r)
    (f : (I → X) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ u, (d.inside hr s t).mass u * f (fun j => update u.1 r u.2 (v j))) ≤
      cap V B * ∑ y, (∏ i, d.μ (v i) (y i)) * f y := by
  let μ' := ρ d.μ r s t
  have he (x : V → X) : leftMass d.μ r s t r x = ∏ i, μ' i (x i) := by
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i = r
    · simp [μ', ρ, h]
    exact ite_eq_right h
  have hp (x : V → X) (z : X) : (fun j => update x r z (v j)) = fun j => x (v j) :=
    funext fun j => update_of_ne (ha j).2.2 z x
  have hn := rho_nonneg d.μ d.nonneg r s t
  have hc := rho_le d.μ d.one d.mass r s t
  have hu := ContinuousGrid.PairMass.marginal_bound μ' v hv d.one hn hc f hf
  have hi (i : I) (z : X) : μ' (v i) z = d.μ (v i) z := by
    simp [μ', ρ, (ha i).1, (ha i).2.1, (ha i).2.2]
  simp_rw [hi] at hu
  rw [Fintype.sum_prod_type]
  simp only [Modes.TriangleData.mass, inside, model, hp, he, ← Finset.sum_mul, ← Finset.mul_sum,
    d.inside_right_mass r s t, mul_one]
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [cap, pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans d.one) _) d.one
  · exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun i _ => d.nonneg _ _) (hf y)

end Entangled.Atom.Triangle.Local
