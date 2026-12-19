module

public import Entangled.PlaneColumnIntegral
public import Entangled.ShiftScalar

/-!
# Scalar heat estimate on the full vertex set

The column Hessian of the scalar functional vanishes even for two
distinct non-row directions. Inactive vertices can therefore be kept.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Finset

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (R : Reference V D) {r i : V}

namespace Reference

theorem scalar_Q_mixed (r i : V) (K : D → D → ℝ) (t : ℝ) (p : V → ℝ)
    {j k : V} (hj : j ≠ r) (hk : k ≠ r) :
    R.Q (scalar r i K) t p j k = 0 := by
  have he := scalar_smooth r i K
  have hs := R.Q_symmetric (scalar r i K) (t := t) p
    (Filter.Eventually.of_forall (he.differentiable (by norm_num)))
    ((he.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) _) j k
  have hx (a : D) : R.first t p j r a = 0 := by simp [first, hj.symm]
  have hy (a : D) : R.first t p k r a = 0 := by simp [first, hk.symm]
  have hu := scalar_column r i K (R.mass t p) (R.first t p j + R.first t p k)
    (fun a => by simp [hx,hy])
  simp only [map_add, _root_.add_apply,
    scalar_column r i K _ _ hx, scalar_column r i K _ _ hy] at hu
  unfold Q at hs ⊢
  linarith only [hs, congrArg (fun u => t ^ 2 * u) hu]

theorem scalar_heat (hne : r ≠ i) (K : D → D → ℝ) (t : ℝ) (p : V → ℝ)
    (w : V → V → ℝ) :
    Column.heat r w (R.Q (scalar r i K) t p) =
      ∑ b, R.mass t p i b * (∑ a, t * R.first t p r r a * K a b)^2 := by
  rw [Column.diagonal_split, R.scalar_Q_row hne]
  have hd : (∑ j ∈ univ.erase r, R.Q (scalar r i K) t p j j) = 0 :=
    sum_eq_zero fun j hj => R.scalar_Q_mixed r i K t p (mem_erase.mp hj).1 (mem_erase.mp hj).1
  have hc : Column.cross r w (R.Q (scalar r i K) t p) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
    rw [R.scalar_Q_mixed r i K t p (mem_erase.mp hj).1
      (mem_erase.mp (mem_erase.mp hk).2).1, mul_zero]
  rw [hd,hc]
  ring

end Reference

/-- Scalar row square with any choice of variance in the heat argument. -/
theorem Column.Budget.scalar {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℝ} (hri : r ≠ i) (K : Ω → D → D → ℝ)
    (S : Ω → Reference V D) (t : Ω → ℝ) (p : Ω → V → ℝ) (w : Ω → V → V → ℝ)
    (hn : ∀ᵐ x ∂μ, ∀ b, 0 ≤ (S x).mass (t x) (p x) i b)
    (h : Column.Budget μ r w
      (fun x => (S x).Q (Reference.scalar r i (K x)) (t x) (p x)) M) :
    Column.Diagonal μ (fun x => ∑ b, (S x).mass (t x) (p x) i b *
      (∑ a, t x * (S x).first (t x) (p x) r r a * K x a b)^2) M := by
  obtain ⟨hi,hb⟩ := h
  simp_rw [Reference.scalar_heat _ hri] at hi hb
  exact ⟨hn.mono fun _ hx => sum_nonneg fun b _ => mul_nonneg (hx b) (sq_nonneg _),hi,hb⟩

end Entangled.ContinuousGrid
