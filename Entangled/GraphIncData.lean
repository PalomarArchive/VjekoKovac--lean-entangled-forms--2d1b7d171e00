module

public import Entangled.AtomTriangleExterior

/-!
# Bounded data for a triangle meeting the distinguished edge

Normalize the distinguished edge by K. For a triangle with the first
vertex on that edge there is no exterior weight in the low modes.
The split coordinate is the first triangle vertex itself, whose
exterior measure is normalized counting measure.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e D K B)

open Classical in
def normal (f : E) (x : D × D) : ℝ :=
  if f = e then d.F f x / K else d.F f x

omit [Fintype V] [DecidableEq V] in
theorem normal_bound (r : V) : BoundedAt G d.normal r := by
  intro f _ x
  by_cases h : f = e
  · have hk := zero_lt_one.trans_le d.size
    subst f
    rw [normal, ite_eq_left rfl, abs_div, abs_of_pos hk]
    exact (div_le_one hk).mpr (d.upper x)
  rw [normal, ite_eq_right h]
  exact d.other f h x

omit [Fintype V] [DecidableEq V] in
theorem normal_control (r s t : V) : Control G d.μ d.σ d.normal r s t B :=
  ⟨d.one,d.nonneg,d.mass,d.mult,d.normal_bound r,d.normal_bound s,d.normal_bound t⟩

theorem normal_weight (hr : touch G r e) (s t : V) (x : V → D) (y : D) :
    |coeff G d.σ d.normal r s t r x y| ≤ 1 := by
  have hn : ∀ f, f ≠ e → ∀ a, |d.normal f a| ≤ 1 :=
    fun f hf => d.normal_bound _ f (Or.inl rfl)
  have he := coeff_le (G := G) d.σ d.normal d.mult hn r s t r x y
  simpa only [away, ite_eq_left (Or.inl hr), abs_one] using he

variable [Nonempty D]

theorem inside_left_mass (r s t : V) :
    (∑ x, leftMass d.μ r s t r x) ≤ B ^ Fintype.card V := by
  let f (i : V) (z : D) :=
    if i = r then (Fintype.card D : ℝ)⁻¹ else ρ d.μ r s t i z
  have hf (i : V) (z : D) : 0 ≤ f i z := by
    unfold f
    split
    · positivity
    exact rho_nonneg _ d.nonneg _ _ _ _ _
  change (∑ x : V → D, ∏ i, f i (x i)) ≤ _
  rw [← Fintype.prod_sum, ← card_univ (α := V), ← Finset.prod_const]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun z _ => hf i z) fun i _ => ?_
  by_cases hi : i = r
  · simpa [f, hi, Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero] using d.one
  simpa only [f, ite_eq_right hi] using rho_le d.μ d.one d.mass r s t i

omit [Fintype V] in
theorem inside_right_mass (r s t : V) : ∑ y, ρ d.μ r s t r y = 1 := by
  simp [ρ, Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

theorem inside_marginals (r s t : V) :
    Modes.Marginals (leftMass d.μ r s t r) (ρ d.μ r s t r)
      (fun _ _ => 1) K (cap V B) := by
  have hc := d.one.trans (le_cap V d.one)
  refine ⟨zero_lt_one.trans_le d.size, hc, leftMass_nonneg _ d.nonneg _ _ _ _,
    rho_nonneg _ d.nonneg _ _ _ _, fun _ _ => zero_le_one, fun _ _ => d.size, ?_, ?_⟩
  · intro y
    simp only [mul_one]
    rw [cap, pow_succ]
    exact (d.inside_left_mass r s t).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans d.one) _) d.one)
  · intro x
    simpa only [mul_one, d.inside_right_mass r s t] using
      (d.inside_right_mass r s t).trans_le hc

variable [DecidableEq D]

def inside (hr : touch G r e) (s t : V) :
    Modes.TriangleData D D D (V → D) D K (cap V B) :=
  model (d.normal_control r s t) (d.inside_marginals r s t) (d.normal_weight hr s t)

end Entangled.Atom.Triangle.Local
