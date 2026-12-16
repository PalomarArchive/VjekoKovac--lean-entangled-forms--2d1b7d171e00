module

public import Entangled.Summation
public import Entangled.Targets

@[expose] public section

/-!
# Scalar linearization of a finite dyadic sum

At each box the complex phase may be chosen separately. The resulting
signed sum is real-linear in its input. Nonnegativity of the transition
law enters the domination estimate but is unnecessary for the exact
choice of phase.
-/

noncomputable section
namespace Entangled
variable {D : Type*} [Fintype D]

def sumSigned (w : List D → D → ℝ) (N : ℕ) (u f : List D → ℂ) : ℝ :=
  ∑ n ∈ Finset.range N, level w n [] (fun t => (u t * f t).re)

theorem sumSigned_add (w : List D → D → ℝ) (N : ℕ) (u f g : List D → ℂ) :
    sumSigned w N u (f+g) = sumSigned w N u f + sumSigned w N u g := by
  simp only [sumSigned, Pi.add_apply, mul_add, Complex.add_re, level_add, Finset.sum_add_distrib]

theorem sumSigned_smul (w : List D → D → ℝ) (N : ℕ) (u : List D → ℂ)
    (c : ℝ) (f : List D → ℂ) :
    sumSigned w N u (c • f) = c * sumSigned w N u f := by
  simp only [sumSigned, Pi.smul_apply, mul_smul_comm, Complex.smul_re, smul_eq_mul,
    level_mul, Finset.mul_sum]

theorem sumSigned_le (w : List D → D → ℝ) (N : ℕ) (u f : List D → ℂ)
    (hw : ∀ t d, 0 ≤ w t d) (hu : ∀ t, ‖u t‖ ≤ 1) :
    |sumSigned w N u f| ≤ ∑ n ∈ Finset.range N, level w n [] (fun t => ‖f t‖) := by
  have h (t : List D) : |(u t * f t).re| ≤ ‖f t‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu t)
  unfold sumSigned
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← neg_one_mul, ← level_mul]
    exact level_mono hw n [] fun t _ => by simpa using (abs_le.mp (h t)).1
  · exact Finset.sum_le_sum fun n _ => level_mono hw n [] fun t _ => (abs_le.mp (h t)).2

theorem sumSigned_exists (w : List D → D → ℝ) (N : ℕ) (f : List D → ℂ) :
    ∃ u : List D → ℂ, (∀ t, ‖u t‖ ≤ 1) ∧
      sumSigned w N u f = ∑ n ∈ Finset.range N, level w n [] (fun t => ‖f t‖) := by
  let u := fun t => (‖f t‖ : ℂ) / f t
  refine ⟨u, ?_, ?_⟩
  · intro t
    by_cases h : f t = 0
    · simp [u, h]
    · simp [u, div_self (norm_ne_zero_iff.mpr h)]
  · have he (t : List D) : (u t * f t).re = ‖f t‖ := by
      by_cases h : f t = 0
      · simp [h]
      · simp [u, div_mul_cancel₀ _ h]
    simp_rw [sumSigned, he]

end Entangled
