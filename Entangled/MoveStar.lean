module

public import Entangled.MoveSlice
public import Entangled.MoveLogSize
public import Entangled.MoveLogVariation

/-!
# Products with an optional normalized distinguished edge

A marked edge uses the two scaled square roots of mass. Every other
edge retains its original bounded kernel. The formula for the resulting
matrix agrees with the normalized cell basis for every positive set of
weights, hence throughout a neighbourhood of the base point.
-/

@[expose] public noncomputable section
namespace Entangled.Motion
open Finset Spectral
open scoped Topology

namespace Weights

variable {V D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
    {ν : V → D → ℝ} {τ L : ℝ} {r : V} {i : I → V}
    (W : Weights V D ν τ) (R : Slice ν r L) (S : ∀ j, Slice ν (i j) L)
    (q : Option I) (F : I → D → D → ℝ) (hf : ∀ j x y, |F j x y| ≤ 1)

def columns (hL : 0 ≤ L) : Axis (I → D) (Axis.groupSize I (2*L)) W.e :=
  Axis.pack (fun j => W.axis (S j)) (mul_nonneg zero_le_two hL) W.e_nonneg

def star : Block (W.axis R) (W.columns S R.pos) :=
  Block.ofFactors (if q.isSome then W.scaledFactor R else W.factor R)
    (Factor.pack (A := fun j => W.axis (S j))
      (fun j => if q = some j then W.scaledFactor (S j) else W.factor (S j))
      (mul_nonneg zero_le_two R.pos) W.e_nonneg)
    (fun x y => ∏ j, F j x (y j)) (by
      intro x y
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j _ _))

/-- The factor 1/K is applied once to the column indexed by the mark. -/
def starKernel (s : ℝ) (j : I) (x y : D) : ℝ :=
  F j x y * (if q = some j then W.M s / (W.w s r x * W.w s (i j) y) / (4 / τ^2) else 1)

theorem star_eq (s : ℝ) (hm : 0 < W.M s) (hw : ∀ k x, 0 < W.w s k x) :
    (W.star R S q F hf).val s =
      massBlock (fun x => R.μ x * W.γ s r x)
        (fun j y => (S j).μ y * W.γ s (i j) y) (W.starKernel (r := r) (i := i) q F s) := by
  ext x y
  have hr : Real.sqrt (R.μ x * W.γ s r x) = (W.factor R).val s x :=
    Real.sqrt_mul (R.nonneg _) _
  have hs (j : I) : Real.sqrt ((S j).μ (y j) * W.γ s (i j) (y j)) =
      (W.factor (S j)).val s (y j) := Real.sqrt_mul ((S j).nonneg _) _
  simp only [star, Block.ofFactors, Factor.pack, massBlock, Matrix.of_apply, hr, hs, starKernel,
    prod_mul_distrib]
  cases q with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, reduceCtorEq,
      prod_const_one, mul_one]
    ring
  | some k =>
    simp only [Option.isSome_some, ite_true, Option.some.injEq]
    rw [← mul_prod_erase _ (fun j =>
      (if k = j then W.scaledFactor (S j) else W.factor (S j)).val s (y j)) (mem_univ k),
      ← mul_prod_erase _ (fun j => (W.factor (S j)).val s (y j)) (mem_univ k)]
    have he : (∏ j ∈ univ.erase k,
        (if k = j then W.scaledFactor (S j) else W.factor (S j)).val s (y j)) =
        ∏ j ∈ univ.erase k, (W.factor (S j)).val s (y j) := by
      exact prod_congr rfl fun j hj => by rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
    rw [he, ite_eq_left (rfl : k = k), prod_ite_eq, ite_eq_left (mem_univ k), ← mul_assoc,
      W.scaledFactor_identity R (S k) s hm x (y k) (hw _ _) (hw _ _)]
    ring

theorem star_near [Fintype V] :
    ∀ᶠ s in 𝓝 (0:ℝ), (W.star R S q F hf).val s =
      massBlock (fun x => R.μ x * W.γ s r x)
        (fun j y => (S j).μ y * W.γ s (i j) y) (W.starKernel (r := r) (i := i) q F s) := by
  have hw : ∀ᶠ s in 𝓝 (0:ℝ), ∀ k x, 0 < W.w s k x :=
    Filter.eventually_all.mpr fun k => Filter.eventually_all.mpr fun x =>
      (W.diffw k x).continuousAt.eventually (lt_mem_nhds (W.wpos k x))
  filter_upwards [W.diffM.continuousAt.eventually (lt_mem_nhds W.pos), hw] with s hm hp
  exact W.star_eq R S q F hf s hm hp

theorem columns_speed {H : ℝ} (hL : 0 ≤ L) (hv : ∀ k x, W.speed k x ≤ H) (y : I → D) :
    (W.columns S hL).u y ≤ Fintype.card I * H := by
  change (∑ j, W.speed (i j) (y j)) ≤ _
  simpa using sum_le_sum (s := univ) (fun j _ => hv (i j) (y j))

end Weights

namespace Block

variable {V D I J : Type} [Fintype I] [Fintype J] [Fintype D]
    {B C τ δ H : ℝ} {ν : V → D → ℝ}
    (W : Weights V D ν τ) {a : Axis I B W.e} {b : Axis J C W.e} (F : Block a b)

def off : Block a b.off := ⟨F.val, F.dot, F.diff, F.base, F.speed⟩

private theorem scale (hH : 1 ≤ H) : |W.dM| ≤ W.M 0 * (H * W.e) :=
  W.dM_le.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left W.e_nonneg hH) W.pos.le)

/-- Motion of the trace-log potential on any such block or concatenation. -/
theorem plain [DecidableEq I] (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hH : 1 ≤ H) (ha : B ≤ H) (hb : C ≤ H) :
    |deriv (fun s => W.M s * potential δ (F.val s)) 0| ≤
      (H^2 + 4*H) * (3+2*H^2) * Real.log (2/δ) * W.M 0 * (H * W.e) :=
  (F.control hH ha hb).plain_motion hd hd' W.pos.le W.diffM (scale W hH) F.diff

/-- Motion of the first measure variation. Both A and Q here are
derivatives of the trace-log functional. Use the flipped matrix for
a row insertion and zero on each block missing the selected column. -/
theorem mixed [DecidableEq I] [DecidableEq J] (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hH : 1 ≤ H) (ha : B ≤ H) (hb : C ≤ H) (hv : ∀ x y, a.u x + b.u y ≤ H) :
    let E (s y : ℝ) := potential δ (weightedColumns (F.val s) (y • b.z))
    |deriv (fun s => W.M s * deriv (E s) 0) 0| ≤
      (H^2 + 4*H) * (3+2*H^2) * Real.log (2/δ) * W.M 0 * (H * W.e) +
      W.M 0 * Real.sqrt (12 * H ^ 2 * (3+2*H^2) *
        (Real.log (2/δ) * (H * W.e) * deriv (deriv (E 0)) 0)) :=
  (F.control hH ha hb).mixed_motion_deriv hd hd' W.pos.le W.diffM (scale W hH) F.diff hv

end Block
end Entangled.Motion
