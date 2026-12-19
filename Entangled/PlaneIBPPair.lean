module

public import Entangled.ShiftProjection
public import Entangled.ShiftCone

/-!
# An integrable envelope from two bounded labels

The exterior label 0 may have infinite length, so we retain the two
nonexterior labels of a graph edge. Each pair of enlarged masses has
the same plane integral at all shifts and positive scales. The resulting
envelope need only be finite for the given table and scale window.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open MeasureTheory Set Finset
open scoped ENNReal

def boundedPair (n m : ℕ) (t x y : ℝ) :=
  ∑ a ∈ (Finset.univ.erase (0 : Fin (m+2))), ∑ b ∈ (Finset.univ.erase (0 : Fin (m+2))),
    enlargedMass n m t x a * enlargedMass n m t y b

theorem boundedPair_nonneg (n m : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 ≤ boundedPair n m t x y :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (enlargedMass_nonneg n m ht x a) (enlargedMass_nonneg n m ht y b)

theorem boundedPair_comm (n m : ℕ) (t x y : ℝ) :
    boundedPair n m t x y = boundedPair n m t y x := by
  unfold boundedPair
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Joint measurability, using the same cell representation as the private
enlargedMass_joint lemma in ShiftBudget. -/
theorem enlargedMass_time_measurable (n m : ℕ) (i : Fin (m+2)) :
    Measurable (fun z : ℝ × ℝ => enlargedMass n m z.1 z.2 i) := by
  let s := symbol n m ⁻¹' {i}
  have hs : MeasurableSet s := symbol_measurable n m (measurableSet_singleton i)
  have he (t p : ℝ) : enlargedMass n m t p i = ∫ x in s, Heat.enlarged t (x-p) :=
    integral_indicator hs
  simp_rw [he]
  have hm : Measurable (fun u : (ℝ × ℝ) × ℝ => Heat.enlarged u.1.1 (u.2-u.1.2)) :=
    Heat.enlarged_measurable.comp (measurable_fst.fst.prodMk (measurable_snd.sub measurable_fst.snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem boundedPair_measurable {X : Type*} [MeasurableSpace X] (n m : ℕ)
    {t x y : X → ℝ} (ht : Measurable t) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => boundedPair n m (t p) (x p) (y p)) :=
  Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
    ((enlargedMass_time_measurable n m a).comp (ht.prodMk hx)).mul
      ((enlargedMass_time_measurable n m b).comp (ht.prodMk hy))

variable {V E : Type} [Fintype E] (G : Graph V E) (L : Forms V) (hL : Transverse G L)

include hL

theorem boundedPair_projection (e : E) (n m : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (y : V → ℝ) :
    let F (z : Plane) := boundedPair n m t ((center L z + y) (G.left e)) ((center L z + y) (G.right e))
    let S := Finset.univ.erase (0 : Fin (m+2))
    Integrable F ∧ (∫ z, F z) =
      ∑ _x ∈ S, ∑ _y ∈ S, |(LinearMap.det (edgeMap G L e))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 := by
  intro F S
  let P (a b : Fin (m+2)) (z : Plane) :=
    enlargedMass n m t ((center L z + y) (G.left e)) a *
    enlargedMass n m t ((center L z + y) (G.right e)) b
  have hp (a : Fin (m+2)) (ha : a ∈ S) (b : Fin (m+2)) (hb : b ∈ S) :
      Integrable (P a b) ∧ (∫ z, P a b z) =
        |(LinearMap.det (edgeMap G L e))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2 :=
    fibre_pair_projection G L hL e y n m hn (Heat.enlarged_integrable ht)
      (Heat.enlarged_integrable ht) (Heat.enlarged_mass ht) (Heat.enlarged_mass ht) a b
      (mem_erase.mp ha).1 (mem_erase.mp hb).1
  have hi (a : Fin (m+2)) (ha : a ∈ S) : Integrable (fun z => ∑ b ∈ S, P a b z) :=
    integrable_finsetSum S fun b hb => (hp a ha b hb).1
  refine ⟨integrable_finsetSum S hi, (integral_finsetSum S hi).trans ?_⟩
  refine sum_congr rfl fun a ha =>
    (integral_finsetSum S (f := P a) fun b hb => (hp a ha b hb).1).trans ?_
  exact sum_congr rfl fun b hb => (hp a ha b hb).2

theorem boundedPair_budget {r i : V} (hj : Joined G r i) (n m : ℕ) (hn : 0 < n) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ t : ℝ, 0 < t → ∀ y : V → ℝ,
      (∫⁻ z, ENNReal.ofReal (boundedPair n m t ((center L z + y) r) ((center L z + y) i))) ≤ B := by
  obtain ⟨e, he⟩ := hj
  let S := Finset.univ.erase (0 : Fin (m+2))
  refine ⟨ENNReal.ofReal (∑ _x ∈ S, ∑ _y ∈ S,
    |(LinearMap.det (edgeMap G L e))⁻¹| * (2 * (n:ℝ) / ((m:ℝ)+1)) ^ 2),
    ENNReal.ofReal_lt_top, fun t ht y => ?_⟩
  have hl : G.left e ∈ ({r,i} : Set V) := by rw [he]; simp
  have hr : G.right e ∈ ({r,i} : Set V) := by rw [he]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl hr
  have heq (p : V → ℝ) :
      boundedPair n m t (p r) (p i) = boundedPair n m t (p (G.left e)) (p (G.right e)) := by
    rcases hl with h|h <;> rcases hr with k|k
    · exact (G.distinct e (h.trans k.symm)).elim
    · rw [h,k]
    · rw [h,k, boundedPair_comm]
    · exact (G.distinct e (h.trans k.symm)).elim
  obtain ⟨hi,hi'⟩ := boundedPair_projection G L hL e n m hn ht y
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => boundedPair_nonneg n m ht _ _), hi']

end Entangled.ContinuousGrid
