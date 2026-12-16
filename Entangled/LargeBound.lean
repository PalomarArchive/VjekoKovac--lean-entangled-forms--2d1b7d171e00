module

public import Entangled.LargeSchur
public import Entangled.LargeMeeting
public import Entangled.LargeSum

/-!
# Reassembling the cases of a triangle meeting the distinguished edge

The bounded data d contain the normalized kernel S/K. The incidence
structure specifies whether the actual factor K is restored on the third
edge or on the multiplier at A. The local estimate and its integrated
version charge only the untruncated star quantities. The integrated version
takes the vertex estimates as explicit hypotheses.
-/

open Matrix Finset MeasureTheory
open scoped ENNReal
open Entangled.Spectral
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype H] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq H] [DecidableEq G]
  {K M t : ℝ} {d : TriangleData A B C H G K M}

namespace TriangleData

def mass (d : TriangleData A B C H G K M) (u : H × G) := d.μ u.1 * d.ν u.2

omit [DecidableEq H] [DecidableEq G] in
theorem mass_nonneg (d : TriangleData A B C H G K M) (u : H × G) : 0 ≤ d.mass u :=
  mul_nonneg (d.hw.left u.1) (d.hw.right u.2)

end TriangleData

/-- All data for the unnormalized distinguished edge. The Boolean field is
true when just A is on this edge, and false when the edge itself is Z. -/
structure Incidence (d : TriangleData A B C H G K M) (t : ℝ) where
  external : Bool
  sx : ℝ
  sz : ℝ
  scale : sx * sz = K
  one_vertex : external = true → sz = 1
  two_vertices : external = false → Schur d.Z t
  unit : ∀ h k, d.w h k = 1
  U : H × G → B → ℝ
  D : Matrix B B ℝ
  symm : Dᵀ = D
  hy : ∀ h k, d.Y h k = D * diagonal (U (h,k))
  w : H × G → A → ℝ
  nonneg : ∀ u i, 0 ≤ w u i
  upper : ∀ u i, w u i ≤ K
  weights : ∀ i j, ∑ u, w u i * (d.mass u * U u j ^ 2) ≤ M
  mask : ∀ u, WeightedMask (sx • d.X u.1 u.2) (w u) M

namespace Incidence

variable (b : Incidence d t)

def x (b : Incidence d t) (u : H × G) := b.sx • d.X u.1 u.2

def z (b : Incidence d t) := b.sz • d.Z

/-- The original triangle value before extracting the factor K. -/
def charge (b : Incidence d t) :=
  total d.μ d.ν d.r (fun h k => b.sx • d.X h k) d.Y d.W d.F d.J b.z

def mainCost (b : Incidence d t) (δ : ℝ) :=
  4 * rowHessian δ (fromCols d.F (attach (lifted d.mass b.U) d.J)) b.D +
    6 * M * starA d.mass b.x d.F b.z +
    (4 * M + 2) * M * starC d.mass b.w (Function.uncurry d.W) d.J b.z

def extraCost (b : Incidence d t) (δ : ℝ) :=
  if b.external then
    4 * starA d.mass b.x d.F b.z + M * (64 * M * d.sc.cost δ d.Zᵀ d.Jᵀ)
  else 0

def budget (b : Incidence d t) (δ : ℝ) := b.mainCost δ + b.extraCost δ

omit [DecidableEq H] [DecidableEq G] in
theorem signs (b : Incidence d t) (u : H × G) : (Function.uncurry d.r u)^2 ≤ 1 := by
  have hh := d.hr u.1 u.2
  rw [b.unit, abs_le] at hh
  change d.r u.1 u.2 ^ 2 ≤ 1
  nlinarith only [hh.1, hh.2]

omit [DecidableEq H] [DecidableEq G] in
theorem as_joint (b : Incidence d t) (F : Matrix B A ℝ) (J : Matrix B C ℝ) :
    total d.μ d.ν d.r (fun h k => b.sx • d.X h k) d.Y d.W F J b.z =
      joint d.mass (Function.uncurry d.r) b.x b.U (Function.uncurry d.W) b.D F J b.z := by
  simp only [total, joint, Fintype.sum_prod_type, Function.uncurry, x,
    TriangleData.mass, b.hy]

omit [DecidableEq H] [DecidableEq G] in
theorem scaled (b : Incidence d t) (F : Matrix B A ℝ) (J : Matrix B C ℝ) :
    total d.μ d.ν d.r (fun h k => b.sx • d.X h k) d.Y d.W F J b.z =
      K * total d.μ d.ν d.r d.X d.Y d.W F J d.Z := by
  simp only [total, z, form, Matrix.mul_smul, Matrix.smul_mul, pair_smul, Finset.mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro k _
  conv_rhs => lhs; rw [← b.scale]
  ring

theorem first {δ : ℝ} (hd : 0 < δ) (hk : 1 ≤ K) (hδ : K * δ ≤ t ^ 2) :
    2 * |b.charge - K * total d.μ d.ν d.r d.X d.Y d.W (cut d.F t) (cut d.J t) d.Z| ≤
      b.mainCost δ := by
  rw [charge, ← b.scaled, b.as_joint, b.as_joint]
  exact meeting hd hk (zero_le_one.trans d.hw.one) hδ d.mass _
    d.mass_nonneg b.signs b.x b.U _ b.D b.symm d.F d.J b.z b.w b.nonneg b.upper
    b.mask (fun u => d.hz u.1 u.2) b.weights

theorem second {δ : ℝ} (hd : 0 < δ) (ht : 0 < t) (hδ : K * δ ≤ t ^ 2) :
    2 * |K * total d.μ d.ν d.r d.X d.Y d.W (cut d.F t) (cut d.J t) d.Z -
      K * d.trunc t| ≤ b.extraCost δ := by
  rw [TriangleData.trunc]
  cases h : b.external with
  | false =>
    rw [(b.two_vertices h).cut_eq]
    simp [extraCost, h]
  | true =>
    have hz : b.z = d.Z := by rw [z, b.one_vertex h, one_smul]
    have hs : b.sx = K := by simpa only [b.one_vertex h, mul_one] using b.scale
    have hh := weighted_exceptional (X := fun h k => b.sx • d.X h k)
      hd ht hδ (zero_le_one.trans d.hw.one) d.hw d.hr d.sc d.hy
      (fun h k => (d.hz h k).symm) d.F d.J d.Z
    have h₀ (Z : Matrix A C ℝ) :
        total d.μ d.ν d.r (fun h k => b.sx • d.X h k) d.Y d.W
          (cut d.F t) (cut d.J t) Z =
        K * total d.μ d.ν d.r d.X d.Y d.W (cut d.F t) (cut d.J t) Z := by
      simp only [total, form, Matrix.mul_smul, Matrix.smul_mul, pair_smul, Finset.mul_sum, hs]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [total_sub, h₀, h₀] at hh
    simp only [extraCost, h, ite_true, hz, starA, Fintype.sum_prod_type,
      TriangleData.mass, x]
    simpa only [b.unit, one_mul] using hh

/-- Both high-mode regimes in a single estimate. The residual is exactly
K times the normalized, triply truncated triangle. -/
theorem pointwise {δ : ℝ} (hd : 0 < δ) (hk : 1 ≤ K) (ht : 0 < t)
    (hδ : K * δ ≤ t ^ 2) :
    2 * |b.charge - K * d.trunc t| ≤ b.budget δ := by
  unfold budget
  linarith only [b.first hd hk hδ, b.second hd ht hδ,
    abs_sub_le b.charge
      (K * total d.μ d.ν d.r d.X d.Y d.W (cut d.F t) (cut d.J t) d.Z) (K * d.trunc t)]

end Incidence

/-- Uniform outer estimate for either position of the distinguished edge.
R bounds K times the initial cutoff, as in the final paragraph of §3.4.
The two inputs to the estimate are the high-mode vertex budget and the
summed *untruncated* Hessians at each band. No measurability assumptions
are made on projections or singular bases. -/
theorem incident_bound {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (d : Ω → TriangleData A B C H G K M) (b : ∀ x, Incidence (d x) t)
    {δ₀ R B₀ B₁ P : ℝ} (hd₀ : 0 < δ₀) (hK : 1 ≤ K) (hM : 0 ≤ M) (ht : 0 < t)
    (hkδ : K * δ₀ ≤ t ^ 2) (hR : K * t ≤ R) (hB : 0 ≤ B₁) (hP : 1 ≤ P)
    (hbudget : AEMeasurable (fun x => ENNReal.ofReal ((b x).budget δ₀)) m)
    (h₀ : (∫⁻ x, ENNReal.ofReal ((b x).budget δ₀) ∂m) ≤ ENNReal.ofReal B₀)
    (k : ℕ) (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, K * δ n ≤ (t * (1/2)^n / 2)^2)
    (hmeas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal ((d x).stars (δ n))) m)
    (hs : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal ((d x).stars (δ n)) ∂m) ≤
      ENNReal.ofReal (B₁ * (P + n)^k)) :
    (∫⁻ x, ‖(b x).charge‖ₑ ∂m) ≤ ENNReal.ofReal B₀ +
      ENNReal.ofReal (32 * M * R * B₁ * P^k * ∑' n, Triangle.geom k n) := by
  have hk := zero_le_one.trans hK
  have hpt (x : Ω) : ‖(b x).charge‖ₑ ≤ ENNReal.ofReal ((b x).budget δ₀) +
      ENNReal.ofReal K * ‖(d x).trunc t‖ₑ := by
    have hu := (b x).pointwise hd₀ hK ht hkδ
    have he := abs_add_le ((b x).charge - K * (d x).trunc t) (K * (d x).trunc t)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hk] at he
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hk]
    apply le_trans _ ENNReal.ofReal_add_le
    have hnn := abs_nonneg ((b x).charge - K * (d x).trunc t)
    exact ENNReal.ofReal_le_ofReal (by linarith only [hu, he, hnn])
  apply (lintegral_mono (μ := m) hpt).trans
  rw [lintegral_add_left' hbudget, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply add_le_add h₀
  apply (mul_le_mul_right (short_modes m d ht hM hB hP k δ hd hδ hmeas hs) _).trans
  rw [← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  have hg : 0 ≤ ∑' n, Triangle.geom k n := tsum_nonneg fun n => by unfold Triangle.geom; positivity
  have hp := zero_le_one.trans hP
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 32 * M)) hB)
      (pow_nonneg hp k)) hg)
  exact le_of_eq (by ring)

end Entangled.Modes
