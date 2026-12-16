module

public import Entangled.AtomTriangleData

/-!
# An exceptional edge outside the triangle

Here the weight is the absolute exceptional kernel itself. Its two
marginals are bounded by the hypotheses on individual vertices.
The final estimate uses the six Hessian budgets of the unprojected stars.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Matrix Function MeasureTheory
open scoped ENNReal

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable {G : Graph V E} {e : E} {r s t : V} {K B : ℝ}

/-- The real data of the local reweighted form. -/
structure Local (G : Graph V E) (e : E) (D : Type) [Fintype D] (K B : ℝ) where
  μ : V → D → ℝ
  σ : V → D → ℝ
  F : E → D × D → ℝ
  size : 1 ≤ K
  one : 1 ≤ B
  nonneg : ∀ i a, 0 ≤ μ i a
  mass : ∀ i, ∑ z, μ i z ≤ B
  mult : ∀ i a, |σ i a| ≤ 1
  other : ∀ f, f ≠ e → ∀ a, |F f a| ≤ 1
  upper : ∀ a, |F e a| ≤ K
  row : ∀ a, ∑ b, μ (G.right e) b * |F e (a,b)| ≤ B
  col : ∀ b, ∑ a, μ (G.left e) a * |F e (a,b)| ≤ B

def Apart (G : Graph V E) (e : E) (r s t : V) : Prop :=
  ¬ touch G r e ∧ ¬ touch G s e ∧ ¬ touch G t e

omit [Fintype V] [DecidableEq V] in
theorem Apart.left (ha : Apart G e r s t) :
    ¬ (G.left e = r ∨ G.left e = s ∨ G.left e = t) := by
  rintro (h|h|h)
  · exact ha.1 (.inl h)
  · exact ha.2.1 (.inl h)
  · exact ha.2.2 (.inl h)

omit [Fintype V] [DecidableEq V] in
theorem Apart.right (ha : Apart G e r s t) :
    ¬ (G.right e = r ∨ G.right e = s ∨ G.right e = t) := by
  rintro (h|h|h)
  · exact ha.1 (.inr h)
  · exact ha.2.1 (.inr h)
  · exact ha.2.2 (.inr h)

omit [Fintype D] in
theorem coeff_le (σ : V → D → ℝ) (F : E → D × D → ℝ)
    (hσ : ∀ i a, |σ i a| ≤ 1) (hF : ∀ f, f ≠ e → ∀ a, |F f a| ≤ 1)
    (r s t v : V) (x : V → D) (y : D) :
    |coeff G σ F r s t v x y| ≤ |away G F r s t (update x v y) e| := by
  classical
  rw [coeff,rest,abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
  · apply product_bound
    intro i
    split
    · simp
    simpa using hσ i (update x v y i)
  rw [abs_prod, ← mul_prod_erase _ _ (mem_univ e)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply le_trans (b := ∏ _f ∈ (univ.erase e), (1:ℝ)) _ (by simp)
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro f hf
  unfold away
  split
  · simp
  exact hF f (mem_erase.mp hf).1 _

namespace Local

variable (d : Local G e D K B)

def value : ℝ := ∑ x : V → D, (∏ i, d.μ i (x i) * d.σ i (x i)) *
    ∏ j, d.F j (x (G.left j), x (G.right j))

theorem value_complex :
    total G d.μ (fun i a => (d.σ i a : ℂ)) (fun j a => (d.F j a : ℂ)) = (d.value : ℂ) := by
  unfold total value
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
theorem regular (h : ¬ touch G r e) : BoundedAt G d.F r := by
  intro f hf
  exact d.other f (by rintro rfl; exact h hf)

omit [Fintype V] [DecidableEq V] in
theorem exterior_control (ha : Apart G e r s t) :
    Control G d.μ d.σ d.F r s t B :=
  ⟨d.one,d.nonneg,d.mass,d.mult,d.regular ha.1,d.regular ha.2.1,d.regular ha.2.2⟩

def weight (x : V → D) (y : D) := |d.F e (x (G.left e),y)|

theorem exterior_weight (ha : Apart G e r s t) (x : V → D) (y : D) :
    |coeff G d.σ d.F r s t (G.right e) x y| ≤ d.weight x y := by
  have he := coeff_le (G := G) d.σ d.F d.mult d.other r s t (G.right e) x y
  simpa [away,ha.1,ha.2.1,ha.2.2,edgeVal,G.distinct e,weight] using he

variable [Nonempty D]

theorem exterior_marginals (ha : Apart G e r s t) :
    Modes.Marginals (leftMass d.μ r s t (G.right e)) (ρ d.μ r s t (G.right e))
      d.weight K (cap V B) := by
  refine marginals d.μ (zero_lt_one.trans_le d.size) d.one d.nonneg d.mass (G.distinct e)
    (fun a b => |d.F e (a,b)|) (fun _ _ => abs_nonneg _) (fun _ _ => d.upper _) ?_ ?_
  · intro a; simpa [ρ,ha.right] using d.row a
  · intro b; simpa [ρ,ha.left] using d.col b

variable [DecidableEq D]

def exterior (ha : Apart G e r s t) : Modes.TriangleData D D D (V → D) D K (cap V B) :=
  model (d.exterior_control ha) (d.exterior_marginals ha) (d.exterior_weight ha)

theorem exterior_eq (ha : Apart G e r s t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    (d.exterior ha).trunc B = d.value :=
  model_eq (d.exterior_control ha) (d.exterior_marginals ha) (d.exterior_weight ha) hrs hrt hst

/-- The weighted triangle bound for the graph form, conditional on
the integrated Hessian bounds at all the indicated regularizations. -/
theorem exterior_bound {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (u : Ω → Local G e D K B) (ha : Apart G e r s t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (hB : 1 ≤ B)
    {R P : ℝ} (hR : 0 ≤ R) (hP : 1 ≤ P) (k : ℕ)
    (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, K * δ n ≤ (B * (1/2)^n / 2)^2)
    (hmeas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (((u x).exterior ha).stars (δ n))) m)
    (hs : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal (((u x).exterior ha).stars (δ n)) ∂m) ≤
      ENNReal.ofReal (R * (P + n)^k)) :
    (∫⁻ x, ‖(u x).value‖ₑ ∂m) ≤ ENNReal.ofReal
      (32 * cap V B * B * R * P^k * ∑' n, Entangled.Triangle.geom k n) := by
  have hp := zero_lt_one.trans_le hB
  simp_rw [← fun x => (u x).exterior_eq ha hrs hrt hst]
  exact Modes.short_modes m (fun x => (u x).exterior ha) hp (hp.le.trans (le_cap V hB))
    hR hP k δ hd hδ hmeas hs

end Local
end Entangled.Atom.Triangle
