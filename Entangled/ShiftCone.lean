module

public import Entangled.ShiftCells
public import Entangled.EnlargedDensity
public import Mathlib.Analysis.Calculus.Rademacher

/-!
# Nontangential weights for the finite-grid Gaussian problem

The construction in §6.1 involves one centre at each endpoint of the
distinguished edge, and both centres in the common normalizer. We work
with the maximum norm, including on the one-coordinate centre space.
The two scale exponents in `Cone.Control` are one and two, respectively.
-/

@[expose] public noncomputable section
namespace Entangled.Cone.Control

open MeasureTheory Set Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {d : ℕ} {τ B : ℝ} {f : ℝ × (ι → ℝ) → ℝ}

theorem continuousAt_envelope (hf : Control f d τ B)
    {z : ℝ × (ι → ℝ)} (hz : 0 < z.1) :
    ContinuousAt (fun w : ℝ × (ι → ℝ) => envelope f w.1 w.2) z := by
  have hh : {w : ℝ × (ι → ℝ) | z.1/2 ≤ w.1} ∈ 𝓝 z :=
    continuousAt_fst.eventually (le_mem_nhds (half_lt_self hz))
  exact ((hf.lipschitz (half_pos hz)).continuousOn z (mem_of_mem_nhds hh)).continuousAt hh

/-- Differentiate the cone supremum on countably many positive half-spaces. -/
theorem ae_differentiable_envelope (hf : Control f d τ B) :
    ∀ᵐ z : ℝ × (ι → ℝ) ∂volume, 0 < z.1 →
      DifferentiableAt ℝ (fun w : ℝ × (ι → ℝ) => envelope f w.1 w.2) z := by
  have : (volume : Measure (ℝ × (ι → ℝ))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hi (n : ℕ) := (hf.lipschitz (by positivity : 0 < ((n:ℝ)+1)⁻¹))
    |>.ae_differentiableWithinAt_of_mem (μ := volume)
  filter_upwards [ae_all_iff.mpr hi] with z hz ht
  obtain ⟨n,hn⟩ := exists_nat_gt z.1⁻¹
  have h : ((n:ℝ)+1)⁻¹ < z.1 :=
    (inv_lt_comm₀ (by positivity) ht).mpr (hn.trans (lt_add_one _))
  have hs : {w : ℝ × (ι → ℝ) | ((n:ℝ)+1)⁻¹ ≤ w.1} ∈ 𝓝 z :=
    continuousAt_fst.eventually (le_mem_nhds h)
  exact (hz n h.le).differentiableAt hs

/-- The full gradient bound a.e. on the scale-centre space. -/
theorem ae_envelope_gradient [DecidableEq ι] (hf : Control f d τ B) :
    ∀ᵐ z : ℝ × (ι → ℝ) ∂volume, 0 < z.1 →
      let A := fderiv ℝ (fun w : ℝ × (ι → ℝ) => envelope f w.1 w.2) z
      (∑ i, |A (0, Pi.single i 1)|) ≤ -A (1,0) ∧
        -A (1,0) ≤ (d:ℝ) * envelope f z.1 z.2 / z.1 := by
  filter_upwards [hf.ae_differentiable_envelope] with z hz ht
  exact hf.differential ht z.2 _ (hz ht).hasFDerivAt

end Entangled.Cone.Control

namespace Entangled.ContinuousGrid

open MeasureTheory Set Cone

/-- Enlarged reference masses on the same cells as the shifted Gaussians. -/
def enlargedMass (n m : ℕ) (t p : ℝ) (i : Fin (m+2)) : ℝ :=
  ∫ x, fibre n m (Heat.enlarged t) p i x

theorem enlargedMass_nonneg (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) (i : Fin (m+2)) :
    0 ≤ enlargedMass n m t p i :=
  integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => (Heat.enlarged_pos ht _).le) x

theorem enlargedMass_sum (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    ∑ i, enlargedMass n m t p i = 1 :=
  (sum_fibre n m (Heat.enlarged_integrable ht) p).trans (Heat.enlarged_mass ht)

theorem enlargedMass_scale (n m : ℕ) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h)
    (p : ℝ) (i : Fin (m+2)) :
    enlargedMass n m t p i ≤ (1+h/t) * enlargedMass n m (t+h) p i := by
  unfold enlargedMass
  rw [← integral_const_mul]
  apply integral_mono (fibre_integrable n m (Heat.enlarged_integrable ht) p i)
    ((fibre_integrable n m (Heat.enlarged_integrable (by positivity)) p i).const_mul _)
  intro x
  by_cases hx : symbol n m x = i
  · simpa only [fibre, Set.mem_preimage, Set.mem_singleton_iff, hx, indicator_of_mem,
      Set.mem_ofPred] using Heat.enlarged_scale ht hh (x-p)
  · simp [fibre, hx]

/-- Passing between a finite cell sum and the original convolution. -/
theorem enlargedMass_sum_mul (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ)
    (u : Fin (m+2) → ℝ) :
    (∑ i, enlargedMass n m t p i * u i) =
      ∫ x, Heat.enlarged t (x-p) * u (symbol n m x) := by
  simp_rw [enlargedMass, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ =>
    (fibre_integrable n m (Heat.enlarged_integrable ht) p i).mul_const (u i))]
  apply integral_congr_ae
  filter_upwards with x
  simp [fibre, Set.indicator]

variable {m : ℕ}

/-- The endpoint data in §6.1 for a finite nonnegative table. The other
endpoint uses the transposed table. Clipping is done before the supremum. -/
def endpointData (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) (z : ℝ × (Fin 1 → ℝ)) : ℝ :=
  max (τ/2) (∑ j, enlargedMass n m z.1 (z.2 0) j * U i j)

/-- Value of the endpoint weight on cell i at scale t and opposite centre p. -/
def endpoint (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (i : Fin (m+2)) (t p : ℝ) : ℝ :=
  Cone.envelope (endpointData n τ U i) t (fun _ => p)

/-- The average of the endpoint weight in the first centre. -/
def endpointMean (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t p q : ℝ) : ℝ :=
  ∑ i, enlargedMass n m t p i * endpoint n τ U i t q

/-- Common normalizer data. Both orders of the two coordinates enter. -/
def normalData (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (z : ℝ × (Fin 2 → ℝ)) : ℝ :=
  max τ (max (endpointMean n τ U z.1 (z.2 0) (z.2 1))
    (endpointMean n τ (Function.swap U) z.1 (z.2 1) (z.2 0)))

def normal (n : ℕ) (τ : ℝ) (U : Fin (m+2) → Fin (m+2) → ℝ)
    (t p q : ℝ) : ℝ :=
  Cone.envelope (normalData n τ U) t ![p, q]

variable (n : ℕ) {τ : ℝ} {U : Fin (m+2) → Fin (m+2) → ℝ}

private theorem enlargedMean_le {t : ℝ} (ht : 0 < t) (p : ℝ)
    (u : Fin (m+2) → ℝ) (hu : ∀ i, u i ≤ 1) :
    (∑ i, enlargedMass n m t p i * u i) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (enlargedMass_nonneg n m ht p i) (hu i)) ?_
  exact (enlargedMass_sum n m ht p).le

theorem endpoint_control (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    (i : Fin (m+2)) : Control (endpointData n τ U i) 1 (τ/2) 1 := by
  refine ⟨div_nonneg hτ.1 (by norm_num : (0:ℝ) ≤ 2), fun _ _ _ => le_max_left _ _, ?_, ?_⟩
  · intro t ht p
    exact max_le (by linarith [hτ.2] : τ/2 ≤ 1)
      (enlargedMean_le n ht (p 0) (U i) (fun j => (hU i j).2))
  intro t ht p h hh
  have hc : 1 ≤ 1+h/t := le_add_of_nonneg_right (by positivity)
  have hc' : 0 ≤ 1+h/t := by positivity
  unfold endpointData
  simp only [pow_one]
  rw [mul_max_of_nonneg _ _ hc']
  refine max_le_max (le_mul_of_one_le_left (div_nonneg hτ.1 (by norm_num : (0:ℝ) ≤ 2)) hc) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right
    (enlargedMass_scale n m ht hh (p 0) j) (hU i j).1).trans_eq (mul_assoc _ _ _)

theorem endpoint_bounds (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    (i : Fin (m+2)) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    τ/2 ≤ endpoint n τ U i t p ∧ endpoint n τ U i t p ≤ 1 :=
  (endpoint_control n hτ hU i).bounds ht (fun _ => p)

theorem endpointMean_scale (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) (p q : ℝ) :
    endpointMean n τ U t p q ≤ (1+h/t)^2 * endpointMean n τ U (t+h) p q := by
  unfold endpointMean
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := (endpoint_control n hτ hU i).growth ht (fun _ => q) hh
  rw [pow_one] at hi
  have hpos := (div_nonneg hτ.1 (by norm_num : (0:ℝ) ≤ 2)).trans (endpoint_bounds n hτ hU i ht q).1
  refine (mul_le_mul (enlargedMass_scale n m ht hh p i) hi hpos
    (mul_nonneg (by positivity) (enlargedMass_nonneg n m (by positivity) p i))).trans_eq ?_
  rw [pow_two, mul_mul_mul_comm]
  rfl

theorem normal_control (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1) :
    Control (normalData n τ U) 2 τ 1 := by
  have hU' : ∀ i j, Function.swap U i j ∈ Icc (0 : ℝ) 1 := fun i j => hU j i
  refine ⟨hτ.1, fun _ _ _ => le_max_left _ _, ?_, ?_⟩
  · intro t ht p
    exact max_le hτ.2 (max_le
      (enlargedMean_le n ht (p 0) _ (fun i => (endpoint_bounds n hτ hU i ht (p 1)).2))
      (enlargedMean_le n ht (p 1) _ (fun i => (endpoint_bounds n hτ hU' i ht (p 0)).2)))
  intro t ht p h hh
  have hc : 1 ≤ (1+h/t)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  unfold normalData
  rw [mul_max_of_nonneg _ _ (zero_le_one.trans hc), mul_max_of_nonneg _ _ (zero_le_one.trans hc)]
  exact max_le_max (le_mul_of_one_le_left hτ.1 hc)
    (max_le_max (endpointMean_scale n hτ hU ht hh (p 0) (p 1))
      (endpointMean_scale n hτ hU' ht hh (p 1) (p 0)))

theorem normal_bounds (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    τ ≤ normal n τ U t p q ∧ normal n τ U t p q ≤ 1 :=
  (normal_control n hτ hU).bounds ht ![p, q]

/-- The enlarged row marginal is controlled by its own endpoint weight. -/
theorem marginal_le_endpoint (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    (i : Fin (m+2)) {t : ℝ} (ht : 0 < t) (p : ℝ) :
    (∑ j, enlargedMass n m t p j * U i j) ≤ endpoint n τ U i t p :=
  le_trans (le_max_right (τ/2) _) (le_csSup
    ((endpoint_control n hτ hU i).bounded ht (fun _ => p))
    (mem_image_of_mem _ (mem_region _ _)))

/-- Both mean inequalities for the enlarged reference measures. -/
theorem endpointMean_le_normal (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    endpointMean n τ U t p q ≤ normal n τ U t p q ∧
    endpointMean n τ (Function.swap U) t q p ≤ normal n τ U t p q := by
  have hh : normalData n τ U (t, ![p, q]) ≤ normal n τ U t p q :=
    le_csSup ((normal_control n hτ hU).bounded ht ![p, q])
      (mem_image_of_mem _ (mem_region _ _))
  exact ⟨le_trans (le_max_of_le_right (le_max_left _ _)) hh,
    le_trans (le_max_of_le_right (le_max_right _ _)) hh⟩

/-- All enlarged-mass bounds can be used on an arbitrary family of
nonnegative reference masses dominated by C times the enlarged ones. -/
theorem reference_bounds (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (p q : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ν : Fin (m+2) → ℝ) (hν : ∀ i, ν i ≤ C * enlargedMass n m t p i) :
    (∑ i, ν i * endpoint n τ U i t q) ≤ C * normal n τ U t p q ∧
    ∀ j, (∑ i, ν i * U i j) ≤ C * endpoint n τ (Function.swap U) j t p := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (endpointMean_le_normal n hτ hU ht p q).1 hC)
    rw [endpointMean, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hν i)
      ((div_nonneg hτ.1 (by norm_num : (0:ℝ) ≤ 2)).trans (endpoint_bounds n hτ hU i ht q).1)
  · intro j
    have hu : ∀ a b, Function.swap U a b ∈ Icc (0 : ℝ) 1 := fun a b => hU b a
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (marginal_le_endpoint n hτ hu j ht p) hC)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_right (hν i) (hU i j).1).trans_eq (mul_assoc _ _ _)

theorem shiftMass_le_enlargedMass (n m : ℕ) {t : ℝ} (ht : 0 < t) (p : ℝ) (i : Fin (m+2)) :
    shiftMass n m t p i ≤ 4^8 * enlargedMass n m t p i := by
  unfold shiftMass enlargedMass
  rw [← integral_const_mul]
  apply integral_mono (fibre_integrable n m (Heat.g_integrable (by positivity)) p i)
    ((fibre_integrable n m (Heat.enlarged_integrable ht) p i).const_mul _)
  intro x
  by_cases hx : symbol n m x = i
  · simpa [fibre, hx] using Heat.gaussian_le_enlarged (by norm_num : (1:ℝ) ≤ 2) le_rfl ht (x-p)
  · simp [fibre, hx]

/-- At each fixed centre the integral of the absolute derivative over
any positive scale interval is bounded by the initial excess. -/
theorem endpoint_variation (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    (i : Fin (m+2)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (p : ℝ) :
    IntervalIntegrable (fun t => |deriv (fun s => endpoint n τ U i s p) t|) volume a b ∧
    (∫ t in a..b, |deriv (fun s => endpoint n τ U i s p) t|) ≤ endpoint n τ U i a p - τ/2 :=
  (endpoint_control n hτ hU i).variation ha hab (fun _ => p)

theorem normal_variation (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (p q : ℝ) :
    IntervalIntegrable (fun t => |deriv (fun s => normal n τ U s p q) t|) volume a b ∧
    (∫ t in a..b, |deriv (fun s => normal n τ U s p q) t|) ≤ normal n τ U a p q - τ :=
  (normal_control n hτ hU).variation ha hab ![p, q]

theorem reference_bounds_right (hτ : τ ∈ Icc (0 : ℝ) 1) (hU : ∀ i j, U i j ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (p q : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ν : Fin (m+2) → ℝ) (hν : ∀ j, ν j ≤ C * enlargedMass n m t q j) :
    (∑ j, ν j * endpoint n τ (Function.swap U) j t p) ≤ C * normal n τ U t p q ∧
    ∀ i, (∑ j, ν j * U i j) ≤ C * endpoint n τ U i t q := by
  have hu : ∀ a b, Function.swap U a b ∈ Icc (0 : ℝ) 1 := fun a b => hU b a
  refine ⟨?_, (reference_bounds n hτ hu ht q p hC ν hν).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endpointMean_le_normal n hτ hU ht p q).2 hC)
  rw [endpointMean, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hν j)
    ((div_nonneg hτ.1 (by norm_num : (0:ℝ) ≤ 2)).trans (endpoint_bounds n hτ hu j ht p).1)

end Entangled.ContinuousGrid
