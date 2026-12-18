module

public import Entangled.ShiftCutoff
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Frequency pieces of the Gaussian expansion

This is the localized chain rule argument in §6.3. We take ψ to be the
Fourier transform of the mixed primitive. The same constant works for the
low frequency piece and every annular piece.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer
open scoped SchwartzMap
variable {V : Type} [Fintype V]

def symbolStretch (m j : ℕ) (ψ : 𝓢(V → ℝ, ℂ)) : (V → ℝ) → ℂ :=
  (((2 : ℝ)^j)^m) • (fun x => ψ (((2 : ℝ)^j) • x))

theorem symbolStretch_smooth (m j : ℕ) (ψ : 𝓢(V → ℝ, ℂ)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (symbolStretch m j ψ) :=
  ((ψ.smooth ⊤).comp (contDiff_id.const_smul ((2 : ℝ)^j))).const_smul (((2:ℝ)^j)^m)

/-- On the annulus, one weight order pays for one derivative or one
power of the dilation. The last weight order gives geometric summability. -/
private theorem symbolStretch_bound (m j : ℕ) (ψ : 𝓢(V → ℝ, ℂ)) {B : ℝ} {d : ℕ}
    (hψ : ∀ k ≤ m+d+1, ∀ n ≤ m+d+1, SchwartzMap.seminorm ℝ k n ψ ≤ B)
    (x : V → ℝ) (hx : j = 0 ∨ 1 ≤ ‖x‖) {i : ℕ} (hi : i ≤ d) :
    ‖iteratedFDeriv ℝ i (symbolStretch m j ψ) x‖ ≤ B * ((1:ℝ)/2)^j := by
  have hc : ContDiff ℝ (↑i) (fun u : V → ℝ => ψ (((2:ℝ)^j) • u)) :=
    (ψ.smooth i).comp (contDiff_id.const_smul _)
  rw [symbolStretch, iteratedFDeriv_const_smul_apply hc.contDiffAt, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), iteratedFDeriv_comp_const_smul _ (ψ.smooth i),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rcases hx with rfl | hx
  · have h := (SchwartzMap.le_seminorm ℝ 0 i ψ x).trans
      (hψ 0 (by omega) i (by omega))
    simpa using h
  have hx' : (2:ℝ)^j ≤ ‖((2:ℝ)^j) • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hx
  have h := (SchwartzMap.le_seminorm ℝ (m+i+1) i ψ (((2:ℝ)^j) • x)).trans
    (hψ _ (by omega) i (by omega))
  have hb := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx' (m+i+1)) (norm_nonneg _)).trans h
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hb
  rw [pow_succ _ (m+i), pow_add]
  ring

variable [DecidableEq V]

private def cutoffCost (P : Finset V) (d : ℕ) : ℝ :=
  let p := (Finset.Iic (d,d)).sup (schwartzSeminormFamily ℝ (V → ℝ) ℂ)
  max (p (cutoffFactor P 0)) (p (cutoffFactor P 1))

private theorem cutoffCost_nonneg (P : Finset V) (d : ℕ) : 0 ≤ cutoffCost P d := by
  let p := (Finset.Iic (d,d)).sup (schwartzSeminormFamily ℝ (V → ℝ) ℂ)
  exact (apply_nonneg p (cutoffFactor P 0)).trans (le_max_left _ _)

private theorem cutoff_bound (P : Finset V) (j : ℕ) {d k n : ℕ} (hk : k ≤ d) (hn : n ≤ d)
    (x : V → ℝ) : ‖x‖^k * ‖iteratedFDeriv ℝ n (cutoffFactor P j) x‖ ≤ cutoffCost P d := by
  let p := schwartzSeminormFamily ℝ (V → ℝ) ℂ
  have h : p (k,n) ≤ (Finset.Iic (d,d)).sup p :=
    Finset.le_sup (Finset.mem_Iic.mpr ⟨hk, hn⟩)
  refine (SchwartzMap.le_seminorm ℝ k n _ x).trans
    ((Seminorm.le_def.mp h (cutoffFactor P j)).trans ?_)
  by_cases hj : j = 0
  · rw [hj]
    exact le_max_left _ _
  · rw [cutoffFactor_pos P j hj]
    exact le_max_right _ _

/-- Smooth compactly supported extension of the quotient at every frequency. -/
def symbolPiece (P : Finset V) (ψ : 𝓢(V → ℝ, ℂ)) (j : ℕ) : 𝓢(V → ℝ, ℂ) :=
  have hs : HasCompactSupport (cutoffFactor P j) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (cutoffFactor_support P j)
  (hs.mul_right (f' := symbolStretch P.card j ψ)).toSchwartzMap
    (((cutoffFactor P j).smooth ⊤).mul (symbolStretch_smooth P.card j ψ))

theorem symbolPiece_apply (P : Finset V) (ψ : 𝓢(V → ℝ, ℂ)) (j : ℕ) (v : V → ℝ) :
    symbolPiece P ψ j v = Heat.coefficient P (cutoff V) ψ j v := by
  change cutoffFactor P j v * (symbolStretch P.card j ψ v) = _
  rw [cutoffFactor_apply, Heat.coefficient]
  simp only [symbolStretch, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- Finitely many seminorms of ψ bound the requested seminorms of the
symbols with summable decay. The estimate is uniform in the dyadic index. -/
theorem symbolPiece_bounds (P : Finset V) (d : ℕ) :
    ∃ (d' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(V → ℝ, ℂ)) (B : ℝ), 0 ≤ B →
      (∀ k ≤ d', ∀ n ≤ d', SchwartzMap.seminorm ℝ k n ψ ≤ B) →
      ∀ j, ∀ k ≤ d, ∀ n ≤ d,
        SchwartzMap.seminorm ℝ k n (symbolPiece P ψ j) ≤ C * B * ((1:ℝ)/2)^j := by
  have hc := cutoffCost_nonneg P d
  refine ⟨P.card + d + 1, (2:ℝ)^d * cutoffCost P d, by positivity, ?_⟩
  intro ψ B hB hψ j k hk n hn
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) ?_
  intro x
  have h := norm_iteratedFDeriv_mul_le ((cutoffFactor P j).smooth ⊤)
    (symbolStretch_smooth P.card j ψ) x (n := n) (mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ‖x‖^k)).trans ?_
  rw [Finset.mul_sum]
  let R := B * ((1:ℝ)/2)^j
  have hR : 0 ≤ R := by unfold R; positivity
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * (cutoffCost P d * R) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Finset.mem_range_succ_iff.mp hi
      have hterm : ‖x‖^k * ‖iteratedFDeriv ℝ i (cutoffFactor P j) x‖ *
          ‖iteratedFDeriv ℝ (n-i) (symbolStretch P.card j ψ) x‖ ≤ cutoffCost P d * R := by
        by_cases hx : j = 0 ∨ 1 ≤ ‖x‖
        · exact mul_le_mul (cutoff_bound P j hk (hi'.trans hn) x)
            (symbolStretch_bound P.card j ψ hψ x hx (by omega)) (norm_nonneg _) hc
        · push Not at hx
          rw [cutoffFactor_deriv_zero P j hx.1 x hx.2 i, norm_zero, mul_zero, zero_mul]
          exact mul_nonneg hc hR
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hterm
        (by positivity : 0 ≤ (n.choose i : ℝ)))
      ring
    _ = (2:ℝ)^n * (cutoffCost P d * R) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ (2:ℝ)^d * (cutoffCost P d * R) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = _ := by unfold R; ring

end Entangled.Transfer

