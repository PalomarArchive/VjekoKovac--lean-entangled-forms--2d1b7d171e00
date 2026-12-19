module

public import Entangled.Heat
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# A fixed smooth cutoff for the frequency expansion in §6.3

We use the product norm in the original coordinates. The cutoff is one
on the ball of radius two and vanishes outside the ball of radius four.
Consequently all positive frequency pieces, including their derivatives,
vanish on the open unit ball.
-/

@[expose] public noncomputable section
namespace Entangled.Transfer

open Filter Set Metric
open scoped ContDiff SchwartzMap Topology

def cutoffBump (V : Type) [Fintype V] : ContDiffBump (0 : V → ℝ) :=
  ⟨2, 4, by norm_num, by norm_num⟩

/-- The low-frequency cutoff from the proof of the continuous graph bound. -/
def cutoff (V : Type) [Fintype V] (v : V → ℝ) : ℂ := cutoffBump V v

theorem cutoff_near (V : Type) [Fintype V] : ∀ᶠ v in 𝓝 (0 : V → ℝ), cutoff V v = 1 := by
  filter_upwards [(cutoffBump V).eventuallyEq_one] with v hv
  simp [cutoff, hv]

variable {V : Type} [Fintype V]

theorem cutoff_one (v : V → ℝ) (hv : ‖v‖ ≤ 2) : cutoff V v = 1 := by
  rw [cutoff, (cutoffBump V).one_of_mem_closedBall, Complex.ofReal_one]
  simpa [mem_closedBall, cutoffBump] using hv

theorem cutoff_zero (v : V → ℝ) (hv : 4 ≤ ‖v‖) : cutoff V v = 0 := by
  rw [cutoff, (cutoffBump V).zero_of_le_dist, Complex.ofReal_zero]
  simpa [cutoffBump] using hv

theorem cutoff_smooth (V : Type) [Fintype V] : ContDiff ℝ ∞ (cutoff V) :=
  Complex.ofRealCLM.contDiff.comp (cutoffBump V).contDiff

private theorem piece_smooth (V : Type) [Fintype V] (j : ℕ) :
    ContDiff ℝ ∞ (Heat.piece (cutoff V) j) := by
  have hc := cutoff_smooth V
  by_cases hj : j = 0
  · unfold Heat.piece
    simp only [hj, ite_true]
    exact hc
  · unfold Heat.piece
    simp only [ite_eq_right hj]
    have h : ContDiff ℝ ∞ (fun v : V → ℝ => (2 : ℝ) • v) := by fun_prop
    exact hc.sub (hc.comp h)

private theorem piece_support (V : Type) [Fintype V] (j : ℕ) :
    Function.support (Heat.piece (cutoff V) j) ⊆ closedBall 0 4 := by
  intro v hv
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have h2 : 4 ≤ ‖(2 : ℝ) • v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  exact hv (by simp [Heat.piece, cutoff_zero _ h.le, cutoff_zero _ h2])

theorem cutoff_compact (V : Type) [Fintype V] : HasCompactSupport (cutoff V) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V → ℝ) 4) fun v hv => ?_
  exact cutoff_zero v (by simpa [mem_closedBall] using (not_le.mp
    (show ¬ dist v (0 : V → ℝ) ≤ 4 from hv)).le)

variable [DecidableEq V]

theorem cutoffFactor_smooth (P : Finset V) (j : ℕ) :
    ContDiff ℝ ∞ (fun v => Heat.piece (cutoff V) j v * Complex.exp (Heat.decay P v : ℂ)) := by
  have hd : ContDiff ℝ ∞ (Heat.decay P) := by
    unfold Heat.decay
    fun_prop
  exact (piece_smooth V j).mul (Complex.ofRealCLM.contDiff.comp hd).cexp

theorem cutoffFactor_raw_support (P : Finset V) (j : ℕ) :
    Function.support (fun v => Heat.piece (cutoff V) j v * Complex.exp (Heat.decay P v : ℂ)) ⊆
      closedBall 0 4 := by
  intro v hv
  apply piece_support V j
  intro h
  exact hv (by simp [h])

/-- The smooth factor left after the coordinate factors have cancelled. -/
def cutoffFactor (P : Finset V) (j : ℕ) : 𝓢(V → ℝ, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (cutoffFactor_raw_support P j)).toSchwartzMap (cutoffFactor_smooth P j)

theorem cutoffFactor_apply (P : Finset V) (j : ℕ) (v : V → ℝ) :
    cutoffFactor P j v = Heat.piece (cutoff V) j v * Complex.exp (Heat.decay P v : ℂ) :=
  rfl

theorem cutoffFactor_support (P : Finset V) (j : ℕ) :
    tsupport (cutoffFactor P j) ⊆ Metric.closedBall 0 4 :=
  closure_minimal (cutoffFactor_raw_support P j) Metric.isClosed_closedBall

theorem cutoffFactor_pos (P : Finset V) (j : ℕ) (hj : j ≠ 0) :
    cutoffFactor P j = cutoffFactor P 1 := by
  ext v
  simp [cutoffFactor_apply, Heat.piece, hj]

theorem cutoffFactor_zero (P : Finset V) (j : ℕ) (hj : j ≠ 0) (v : V → ℝ) (hv : ‖v‖ < 1) :
    cutoffFactor P j v = 0 := by
  have h2 : ‖(2 : ℝ) • v‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  simp [cutoffFactor_apply, Heat.piece, hj, cutoff_one _ h2,
    cutoff_one v (by linarith : ‖v‖ ≤ 2)]

theorem cutoffFactor_deriv_zero (P : Finset V) (j : ℕ) (hj : j ≠ 0)
    (v : V → ℝ) (hv : ‖v‖ < 1) (n : ℕ) :
    iteratedFDeriv ℝ n (cutoffFactor P j) v = 0 := by
  have he : (⇑(cutoffFactor P j)) =ᶠ[𝓝 v] 0 := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hv] with u hu
    exact cutoffFactor_zero P j hj u hu
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using
    (EventuallyEq.iteratedFDeriv ℝ he n).eq_of_nhds

end Entangled.Transfer
