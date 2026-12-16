module

public import Entangled.LargeBand

/-!
# Summing all small modes of an actual finite triangle

The bound has the shape of equation (3.4). The only summation hypotheses
concern untruncated row Hessians of two-group stars at the three vertices,
with their six possible orderings. At each point of the outer space the
three cutoffs eventually vanish, without a common terminal level. The
integrable majorant uses no spectral projection, so measurability of a choice
of eigenbasis is unnecessary for the upper estimate.
-/

open Matrix Finset Filter MeasureTheory
open scoped ENNReal Topology
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype H] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq H] [DecidableEq G]
  {K M : ℝ}

/-- Two groups of outside variables, and a bounded star at each of the
triangle vertices. The matrices are real in the normalized cell basis. -/
structure TriangleData (A B C H G : Type*) [Fintype A] [Fintype B] [Fintype C]
    [Fintype H] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq C] (K M : ℝ) where
  μ : H → ℝ
  ν : G → ℝ
  w : H → G → ℝ
  r : H → G → ℝ
  hw : Marginals μ ν w K M
  hr : ∀ h k, |r h k| ≤ w h k
  X : H → G → Matrix A A ℝ
  Y : H → G → Matrix B B ℝ
  W : H → G → Matrix C C ℝ
  hx : ∀ h k, Mask (X h k) M
  hy : ∀ h k, Mask (Y h k) M
  hz : ∀ h k, Mask (W h k) M
  sa : Star μ ν X
  sb : Star μ ν Y
  sc : Star μ ν W
  F : Matrix B A ℝ
  J : Matrix B C ℝ
  Z : Matrix A C ℝ

namespace TriangleData

variable (d : TriangleData A B C H G K M)

/-- All three edges are restricted on the right, using their own Gram matrices. -/
def trunc (l : ℝ) :=
  total d.μ d.ν d.r d.X d.Y d.W (cut d.F l) (cut d.J l) (cut d.Z l)

/-- Exactly the Hessian costs of the three choices of the changing edge.
The factors M account for the remaining bounded vertex multiplier. -/
def stars (δ : ℝ) :=
  (d.sb.cost δ d.F d.J + M * d.sa.cost δ d.Fᵀ d.Z) +
  (d.sc.cost δ d.Jᵀ d.Zᵀ + M * d.sb.cost δ d.J d.F) +
  (d.sa.cost δ d.Z d.Fᵀ + M * d.sc.cost δ d.Zᵀ d.Jᵀ)

/-- Changing the three edges one at a time bounds the difference by
unprojected Hessians. -/
theorem step {δ l : ℝ} (hd : 0 < δ) (hl : 0 < l) (hδ : K * δ ≤ (l/2) ^ 2) :
    |d.trunc l - d.trunc (l/2)| ≤ 32 * M * l * d.stars δ := by
  let t := l / 2
  have ht : 0 < t := by unfold t; positivity
  have htl : t ≤ l := by unfold t; linarith
  have he : l ^ 2 ≤ 4 * t ^ 2 := le_of_eq (by unfold t; ring)
  have hM := zero_le_one.trans d.hw.one
  have hx := fun h k => (d.hx h k).symm
  have hy := fun h k => (d.hy h k).symm
  have hz := fun h k => (d.hz h k).symm
  have h₁ := weighted_band hd ht hδ he htl le_rfl htl le_rfl hM d.hw d.hr d.sb d.sa
    hy d.hz hx d.Jᵀ d.Zᵀ d.F
  have h₂ := weighted_band hd ht hδ he htl le_rfl le_rfl htl hM d.hw d.hr d.sc d.sb
    hz d.hx hy d.Z d.Fᵀ d.Jᵀ
  have h₃ := weighted_band hd ht hδ he le_rfl htl le_rfl htl hM d.hw d.hr d.sa d.sc
    hx d.hy hz d.F d.J d.Z
  let R (x y z : ℝ) := total d.μ d.ν d.r d.X d.Y d.W (cut d.F x) (cut d.J y) (cut d.Z z)
  have hr₁ (x y z : ℝ) :
      R x y z = total d.μ d.ν d.r d.Y d.W d.X (cut d.Jᵀ y) (cut d.Zᵀ z) (cut d.F x) := by
    unfold R
    rw [total_rotate _ _ _ _ _ _ hx hy hz, cut_transpose, cut_transpose]
  have hr₂ (x y z : ℝ) :
      R x y z = total d.μ d.ν d.r d.W d.X d.Y (cut d.Z z) (cut d.Fᵀ x) (cut d.Jᵀ y) := by
    rw [hr₁, total_rotate _ _ _ _ _ _ hy hz hx, cut_transpose, cut_transpose, transpose_transpose]
  rw [total_sub, ← hr₁, ← hr₁, transpose_transpose, transpose_transpose] at h₁
  rw [total_sub, ← hr₂, ← hr₂, transpose_transpose, transpose_transpose] at h₂
  rw [total_sub] at h₃
  change 2 * |R t t l - R t t t| ≤ _ at h₃
  change |R l l l - R t t t| ≤ 32 * M * l * d.stars δ
  unfold stars
  linarith only [h₁,h₂,h₃,abs_sub_le (R l l l) (R t l l) (R t t t),
    abs_sub_le (R t l l) (R t t l) (R t t t)]

omit [DecidableEq G] [DecidableEq H] in
/-- Finite spectra give a terminal zero at each outside parameter separately. -/
theorem terminal (l : ℝ) : ∃ n : ℕ, d.trunc (l * (1/2)^n) = 0 := by
  have ht : Tendsto (fun n : ℕ => (l * (1/2 : ℝ)^n)^2) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
    simpa using ((hh.const_mul l).pow 2)
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, spec d.Z i ≤ (l * (1/2 : ℝ)^n)^2 → spec d.Z i = 0 := by
    apply eventually_all.mpr
    intro i
    rcases (spectrum_nonneg d.Zᵀ i).eq_or_lt with he|he
    · exact Eventually.of_forall fun _ _ => he.symm
    · exact (ht.eventually (gt_mem_nhds he)).mono fun _ hn hle => (not_le_of_gt hn hle).elim
  obtain ⟨n,hn⟩ := h.exists
  refine ⟨n,?_⟩
  rw [trunc, cut_zero d.Z _ hn]
  simp [total, form, pair]

end TriangleData
/-- Uniform in the dimensions and spectra. The hypothesis on the six stars
is the integrated estimate (2.6) at the band regularizations δ n.
Unrestricted positive scales or a finite tree can be used as outer space. -/
theorem short_modes {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (d : Ω → TriangleData A B C H G K M) {l R P : ℝ} (hl : 0 < l)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hP : 1 ≤ P) (k : ℕ)
    (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, K * δ n ≤ (l * (1/2)^n / 2)^2)
    (hmeas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal ((d x).stars (δ n))) m)
    (hs : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal ((d x).stars (δ n)) ∂m) ≤
      ENNReal.ofReal (R * (P + n)^k)) :
    (∫⁻ x, ‖(d x).trunc l‖ₑ ∂m) ≤ ENNReal.ofReal
      (32 * M * l * R * P^k * ∑' n, Triangle.geom k n) := by
  let L (n : ℕ) := l * (1/2)^n
  have hL (n : ℕ) : 0 < L n := by unfold L; positivity
  let W (n : ℕ) (x : Ω) :=
    ENNReal.ofReal (32 * M * L n) * ENNReal.ofReal ((d x).stars (δ n))
  have hm (n : ℕ) : AEMeasurable (W n) m := aemeasurable_const.mul (hmeas n)
  have he (x : Ω) : ‖(d x).trunc l‖ₑ ≤ ∑' n, W n x := by
    obtain ⟨N,hN⟩ := (d x).terminal l
    let f (n : ℕ) := (d x).trunc (L n)
    have h : ∑ n ∈ range N, (f n - f (n + 1)) = (d x).trunc l := by
      rw [sum_range_sub', show f N = 0 from hN, sub_zero]
      simp only [f,L,pow_zero,mul_one]
    rw [← h]
    apply (enorm_sum_le _ _).trans
    apply le_trans _ (ENNReal.sum_le_tsum (f := fun n => W n x) (range N))
    apply sum_le_sum
    intro n _
    have hl' : L (n + 1) = L n / 2 := by unfold L; rw [pow_succ]; ring
    change ‖(d x).trunc (L n) - (d x).trunc (L (n + 1))‖ₑ ≤ _
    unfold W
    rw [hl', Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by have := hL n; positivity)]
    exact ENNReal.ofReal_le_ofReal ((d x).step (hd n) (hL n) (hδ n))
  apply (lintegral_mono (μ := m) he).trans
  rw [lintegral_tsum hm, ← (Triangle.geom_summable k).tsum_mul_left (32 * M * l * R * P^k)]
  have hp := zero_lt_one.trans_le hP
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold Triangle.geom; positivity)
    ((Triangle.geom_summable k).mul_left (32 * M * l * R * P^k))]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold W
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (hs n) _).trans
  rw [← ENNReal.ofReal_mul (by have := hL n; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : P + n ≤ P * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) n)]
  unfold L
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn k) hR) (by positivity)).trans_eq
  rw [mul_pow, Triangle.geom]
  ring

end Entangled.Modes
