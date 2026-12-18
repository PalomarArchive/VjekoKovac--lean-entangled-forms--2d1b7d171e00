module

public import Entangled.MoveResolventEntries

/-!
# Resolvent identity in the original cell variables

At nearby parameters the density-ratio formula gives the same function
as changing the weights inside the kernel and the measures separately.
No reference cell needs to have positive mass.
-/

@[expose] public noncomputable section
namespace Entangled.Motion.Weights
open Spectral Spectral.MoveDual Matrix Real Filter Topology

private theorem eq_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) :
    x = y := le_antisymm ((sq_le_sq₀ hx hy).mp h.le) ((sq_le_sq₀ hy hx).mp h.ge)

private theorem edge_factor {m n a b c d u v p q : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < p) (hq : 0 < q) :
    √(a/c*p) * (√(u*(a/m)) * (m/(a*b)) * √(v*(b/m))) * √(q/(d/b)) =
    √(u*(c/n)*p) * (n/(c*d)) * √(v*(d/n)*q) := by
  refine eq_of_sq (by positivity) (by positivity) ?_
  simp only [mul_pow]
  repeat rw [sq_sqrt (by positivity)]
  field_simp

private theorem block_factor {m n a b u p : ℝ}
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (hp : 0 < p) :
    (√(n/m))⁻¹ * (√(p/(a/b)) * √(u*(a/m))) = √(u*(b/n)*p) := by
  refine eq_of_sq (by positivity) (by positivity) ?_
  simp only [mul_pow, inv_pow]
  repeat rw [sq_sqrt (by positivity)]
  field_simp

variable {V D K : Type} [Fintype D] [Fintype K] [DecidableEq D] [DecidableEq K]
    {ν : V → D → ℝ} {τ : ℝ} (W : Weights V D ν τ)
    {i j : V} {μ ρ P Q : D → ℝ} {H : K → ℝ} {t : ℝ}

theorem scaledEdge_eq (U : D → D → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hρ : ∀ y, 0 ≤ ρ y)
    (ht : 0 < W.M t) (hi : ∀ x, 0 < W.w t i x) (hj : ∀ y, 0 < W.w t j y)
    (hp : ∀ x, 0 < P x) (hq : ∀ y, 0 < Q y) :
    scaledEdge (W.normEdge i j μ ρ U 0 1 1) (W.inverseRatio i t) (W.directRatio j t) P Q =
      W.normEdge i j μ ρ U t P Q := by
  ext x y
  simp only [scaledEdge, mul_diagonal, diagonal_mul, inverseRatio, directRatio,
    normEdge, Atom.matrixOf, Matrix.of_apply, Pi.one_apply, mul_one, γ]
  have h := edge_factor W.pos ht (W.wpos i x) (W.wpos j y) (hi x) (hj y)
    (hμ x) (hρ y) (hp x) (hq y)
  linear_combination U x y * h

theorem scaledBlock_eq (C : Matrix D K ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (ht : 0 < W.M t) (hi : ∀ x, 0 < W.w t i x) (hp : ∀ x, 0 < P x) (H : K → ℝ) :
    scaledBlock (W.normBlock i μ C 0 1 1) (W.M t / W.M 0) (W.inverseRatio i t) P H =
      W.normBlock i μ C t P H := by
  ext x k
  simp only [scaledBlock, Matrix.smul_apply, smul_eq_mul, mul_diagonal, diagonal_mul,
    normBlock, Matrix.of_apply, inverseRatio, Pi.one_apply, mul_one, sqrt_one, γ]
  have h := block_factor W.pos ht (W.wpos i x) (hi x) (hμ x) (hp x)
  linear_combination (C x k * √(H k)) * h

/-- At fixed reference measures the weight and measure variations
inside the original kernel give exactly the moving trace. -/
theorem movingRare_entries (i j : V) (l : ℝ) (U : D → D → ℝ) (C : Matrix D K ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hρ : ∀ y, 0 ≤ ρ y) (z v : D → ℝ) (d : K → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), W.movingRare i j l (W.normEdge i j μ ρ U 0 1 1)
      (W.normBlock i μ C 0 1 1) z v d t =ᶠ[𝓝 0] fun u =>
        W.M t * rarePotential l (W.normEdge i j μ ρ U t (density z u) (density v u))
          (W.normBlock i μ C t (density z u) (density d u)) := by
  have hw (k : V) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, 0 < W.w t k x :=
    eventually_all.mpr fun x =>
      continuousAt_const.eventually_lt (W.diffw k x).continuousAt (W.wpos _ _)
  filter_upwards [hw i, hw j, continuousAt_const.eventually_lt W.diffM.continuousAt W.pos]
    with t hi hj hM
  filter_upwards [density_pos z, density_pos v] with u hz hv
  rw [movingRare, W.scaledEdge_eq U hμ hρ hM hi hj hz hv, W.scaledBlock_eq C hμ hM hi hz]

end Entangled.Motion.Weights
