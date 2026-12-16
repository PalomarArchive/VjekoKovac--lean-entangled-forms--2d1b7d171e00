module

public import Entangled.Scalar
public import Entangled.Interpolation

@[expose] public section

/-!
# Choosing the weight shift in the two-edge estimate

The smaller area m determines the amplitude of the boundary contribution.
The choice c = m/M turns the term c M into m. The resulting constant
depends only on the allowed growth of conditional means.
-/

noncomputable section
namespace Entangled
open Finset

theorem scalar_restrict {E : Type} [Fintype E] [Nonempty E]
    (n : E → ℝ) (hn : ∀ i, 0 < n i) (e f : E) (hall : ∀ i, i = e ∨ i = f) (hef : n e ≤ n f)
    {K R : ℝ} (h : ∀ c : ℝ, 0 < c → c ≤ 1 →
      R ≤ (scalarCost K * Real.log (4/c)) * n e + (2*c)*n f) :
    R ≤ (scalarCost K + 2) * restrictedCost 1 n := by
  have he : univ.inf' univ_nonempty n = n e := by
    refine le_antisymm (inf'_le n (mem_univ e)) ((le_inf'_iff _ _).mpr ?_)
    intro i _
    rcases hall i with rfl | rfl <;> first | exact hef | exact le_rfl
  have hf : univ.sup' univ_nonempty n = n f := by
    refine le_antisymm ((sup'_le_iff _ _).mpr ?_) (le_sup' n (mem_univ f))
    intro i _
    rcases hall i with rfl | rfl <;> first | exact hef | exact le_rfl
  let c := n e / n f
  have hc : 0 < c := div_pos (hn e) (hn f)
  have hc1 : c ≤ 1 := (div_le_one (hn f)).mpr hef
  have hlog := scalar_log hc hc1
  have hratio : 4 * (n f / n e) = 4/c := by rw [div_eq_mul_inv 4 c, inv_div]
  have hcf : (2*c)*n f = 2*n e := by rw [mul_assoc, div_mul_cancel₀ _ (hn f).ne']
  refine (h c hc hc1).trans ?_
  unfold restrictedCost
  simp only [he, hf, hratio, Real.rpow_one, hcf]
  linarith [mul_le_mul_of_nonneg_right hlog (hn e).le]

end Entangled
