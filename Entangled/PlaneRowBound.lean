module

public import Entangled.PlaneRowSteps
public import Entangled.PlaneColumnIntegral

/-!
# Integrated resolvent removal in §6.2

An estimate of size A H³/λ for all resolvent row Hessians and a bound
B H³ for the logarithmic one imply an H⁵ bound for the row square.
The output is a nonnegative integral, as required by the graph tests.
This step is valid on an arbitrary measure space, without finiteness.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Real Finset Entangled.Resolvent Column
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B C l : ℝ} {f g : Ω → ℝ} {Q : ℝ → Ω → ℝ}

/-- The nonnegative integral is bounded without a separate measurability
hypothesis on the minorized function. -/
theorem Column.Diagonal.lintegral_mono (h : Diagonal μ g A) (hf : ∀ᵐ x ∂μ, f x ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal A := by
  refine (MeasureTheory.lintegral_mono_ae
    (hf.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h.integrable h.nonneg]
  exact ENNReal.ofReal_le_ofReal h.bound

namespace WindowData

variable {V E : Type} [Fintype E] {G : Graph V E} {L : Forms V}
  {P : Set V} {n m : ℕ} (D : WindowData G P L n m)

/-- Integrated control of the Chebyshev sum. It costs H² beyond the
uniform coefficient in the individual resolvent inequalities. -/
theorem weighted_Q (hh : 1 ≤ D.H) (hl : 0 < l) (ha : 0 ≤ A)
    (hq : ∀ u, 0 < u → u ≤ l → Diagonal μ (Q u) (A * D.H^3 * u⁻¹)) :
    Diagonal μ (fun x => ∑ j ∈ range (steps D.K + 1), |weight (steps D.K) l j| *
      Q (node (steps D.K) l j) x) (cosh (√2) * (108 * A / l) * D.H^5) := by
  have hm := (steps_bounds D.K_ge_two).1
  let w (j : ℕ) := |weight (steps D.K) l j|
  let u (j : ℕ) := node (steps D.K) l j
  have hb (j : ℕ) := hq (u j) (node_pos hm hl j) (node_bounds hm hl j).2
  have hi (j : ℕ) : Integrable (fun x => w j * Q (u j) x) μ :=
    (hb j).integrable.const_mul _
  have hp := zero_le_one.trans hh
  refine ⟨?_,integrable_finsetSum _ (fun j _ => hi j),?_⟩
  · have hn : ∀ᵐ x ∂μ, ∀ j, 0 ≤ Q (u j) x := ae_all_iff.mpr fun j => (hb j).nonneg
    exact hn.mono fun _ h => sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (h j)
  · rw [integral_finsetSum _ (fun j _ => hi j)]
    calc
      _ ≤ ∑ j ∈ range (steps D.K + 1), w j * (A * D.H^3 * (108 * D.H^2 / l)) := by
        refine sum_le_sum fun j _ => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((hb j).bound.trans
          (mul_le_mul_of_nonneg_left (D.interpolation_rate hh hl j) (by positivity)))
            (abs_nonneg _)
      _ ≤ cosh (√2) * (A * D.H^3 * (108 * D.H^2 / l)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (weight_total_le hm hl) (by positivity)
      _ = _ := by ring

/-- Removal of the exceptional resolvent. In the application C is
the tail coefficient and f is the original signed row square. -/
theorem integrated_recovery (hh : 1 ≤ D.H) (hl : 0 < l) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hq : ∀ u, 0 < u → u ≤ l → Diagonal μ (Q u) (A * D.H^3 * u⁻¹))
    (hg : Diagonal μ g (B * D.H^3))
    (hf : ∀ᵐ x ∂μ, f x ≤ cosh (√2) / 2 *
      (∑ j ∈ range (steps D.K + 1), |weight (steps D.K) l j| *
        Q (node (steps D.K) l j) x) + C * g x) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal ((54 * cosh (√2)^2 * A / l + C * B) * D.H^5) := by
  have hs := D.weighted_Q hh hl ha hq
  have hp : 0 ≤ cosh (√2) / 2 := half_pos (cosh_pos _) |>.le
  refine Column.Diagonal.lintegral_mono ?_ hf
  refine ⟨?_, (hs.integrable.const_mul _).add (hg.integrable.const_mul _), ?_⟩
  · filter_upwards [hs.nonneg,hg.nonneg] with x hx hy
    exact add_nonneg (mul_nonneg hp hx) (mul_nonneg hc hy)
  · rw [integral_add (hs.integrable.const_mul _) (hg.integrable.const_mul _),
      integral_const_mul, integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hs.bound hp)
      (mul_le_mul_of_nonneg_left hg.bound hc)).trans ?_
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (show 3 ≤ 5 by norm_num))
      (mul_nonneg hc hb)
    rw [add_mul]
    exact add_le_add (le_of_eq (by ring)) ((mul_assoc _ _ _).symm.trans_le hw)

end WindowData
end Entangled.ContinuousGrid
