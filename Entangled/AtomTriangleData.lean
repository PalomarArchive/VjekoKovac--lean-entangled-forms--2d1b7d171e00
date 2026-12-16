module

public import Entangled.AtomTriangleStar
public import Entangled.LargeBound

/-!
# From a graph to the finite spectral estimates

The loss B^(card V + 1) accounts for products of masses bounded by B.
All matrix and star data are built from the given graph. An exterior
exceptional kernel needs only two one-dimensional Schur inequalities.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → ℝ) (F : E → D × D → ℝ)

def cap (V : Type) [Fintype V] (B : ℝ) := B ^ (Fintype.card V + 1)

variable {K B : ℝ}

omit [DecidableEq V] in
theorem le_cap (V : Type) [Fintype V] (hB : 1 ≤ B) : B ≤ cap V B := by
  rw [cap, pow_succ]
  exact le_mul_of_one_le_left (zero_le_one.trans hB) (one_le_pow₀ hB)

omit [Fintype V] in
theorem rho_le [Nonempty D] (hB : 1 ≤ B) (hm : ∀ i, ∑ z, μ i z ≤ B)
    (r s t i : V) : ∑ z, ρ μ r s t i z ≤ B := by
  by_cases h : i = r ∨ i = s ∨ i = t
  · simpa [ρ,h,Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero] using hB
  simpa [ρ,h] using hm i

theorem marginal_le [Nonempty D] (hB : 1 ≤ B) (hμ : ∀ i a, 0 ≤ μ i a)
    (hm : ∀ i, ∑ z, μ i z ≤ B) {r s t u v : V} (huv : u ≠ v)
    (f : D → ℝ) (hf : ∀ a, 0 ≤ f a) (hu : ∑ a, ρ μ r s t u a * f a ≤ B) :
    (∑ x, leftMass μ r s t v x * f (x u)) ≤ B ^ Fintype.card V := by
  rw [marginal μ huv]
  apply le_trans (b := ∏ _i : V, B) _ (by simp)
  apply prod_le_prod₀
  · intro i _
    apply sum_nonneg
    intro z _
    split
    · exact mul_nonneg (rho_nonneg μ hμ _ _ _ _ _) (hf _)
    split
    · positivity
    exact rho_nonneg μ hμ _ _ _ _ _
  intro i _
  by_cases h : i = u
  · subst i; simpa using hu
  by_cases h' : i = v
  · simpa [huv.symm,h', Finset.sum_const,nsmul_eq_mul,Fintype.card_ne_zero] using hB
  simpa [h,h'] using rho_le μ hB hm r s t i

theorem marginals [Nonempty D] (hK : 0 < K) (hB : 1 ≤ B)
    (hμ : ∀ i a, 0 ≤ μ i a) (hm : ∀ i, ∑ z, μ i z ≤ B)
    {r s t u v : V} (huv : u ≠ v) (Z : D → D → ℝ) (hn : ∀ a b, 0 ≤ Z a b)
    (hu : ∀ a b, Z a b ≤ K)
    (hr : ∀ a, ∑ b, ρ μ r s t v b * Z a b ≤ B)
    (hc : ∀ b, ∑ a, ρ μ r s t u a * Z a b ≤ B) :
    Modes.Marginals (leftMass μ r s t v) (ρ μ r s t v) (fun x y => Z (x u) y) K (cap V B) := by
  refine ⟨hK,hB.trans (le_cap V hB),leftMass_nonneg μ hμ _ _ _ _,
    rho_nonneg μ hμ _ _ _ _,fun _ _ => hn _ _,fun _ _ => hu _ _,?_,
    fun x => (hr (x u)).trans (le_cap V hB)⟩
  intro b
  apply (marginal_le μ hB hμ hm huv (fun a => Z a b) (fun a => hn a b) (hc b)).trans
  rw [cap,pow_succ]
  exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hB) _) hB

omit [Fintype V] [Fintype D] in
theorem link_bound {r : V} (h : BoundedAt G F r) (s : V) (a b : D) :
    |link G F r s a b| ≤ 1 := by
  apply product_bound
  intro e
  unfold side
  split
  · rename_i he
    split <;> exact h e he.1 _
  simp

omit [Fintype V] in
theorem mat_schur (hB : 1 ≤ B) (hμ : ∀ i a, 0 ≤ μ i a)
    (hm : ∀ i, ∑ z, μ i z ≤ B) {r : V} (h : BoundedAt G F r) (s : V) :
    Modes.Schur (mat G μ F r s) B := by
  apply matrix_schur _ _ (hμ _) (hμ _) _ (zero_le_one.trans hB)
  · intro a
    exact le_trans (sum_le_sum (fun b _ =>
      mul_le_of_le_one_left (hμ s b) (link_bound G F h s a b))) (hm s)
  · intro b
    exact le_trans (sum_le_sum (fun a _ =>
      mul_le_of_le_one_left (hμ r a) (link_bound G F h s a b))) (hm r)

structure Control (r s t : V) (B : ℝ) : Prop where
  one : 1 ≤ B
  nonneg : ∀ i a, 0 ≤ μ i a
  mass : ∀ i, ∑ z, μ i z ≤ B
  mult : ∀ i a, |σ i a| ≤ 1
  first : BoundedAt G F r
  second : BoundedAt G F s
  third : BoundedAt G F t

variable [DecidableEq D] {G μ σ F} {r s t v : V} {w : (V → D) → D → ℝ}
  (h : Control G μ σ F r s t B)
  (hw : Modes.Marginals (leftMass μ r s t v) (ρ μ r s t v) w K (cap V B))
  (hc : ∀ x y, |coeff G σ F r s t v x y| ≤ w x y)

include h hw hc in
def model : Modes.TriangleData D D D (V → D) D K (cap V B) where
  μ := leftMass μ r s t v
  ν := ρ μ r s t v
  w := w
  r := coeff G σ F r s t v
  hw := hw
  hr := hc
  X := block G σ F r s t v
  Y := block G σ F s r t v
  W := block G σ F t r s v
  hx := mask G σ F h.first (h.mult _) hw.one _ _ _
  hy := mask G σ F h.second (h.mult _) hw.one _ _ _
  hz := mask G σ F h.third (h.mult _) hw.one _ _ _
  sa := star G σ F h.first _ _ _ _ _ hw.left hw.right
  sb := star G σ F h.second _ _ _ _ _ hw.left hw.right
  sc := star G σ F h.third _ _ _ _ _ hw.left hw.right
  F := mat G μ F s r
  J := mat G μ F s t
  Z := mat G μ F r t

theorem model_eq [Nonempty D] (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    (model h hw hc).trunc B =
      (∑ x : V → D, (∏ i, μ i (x i) * σ i (x i)) *
        ∏ e, F e (x (G.left e), x (G.right e))) := by
  rw [factor_modes G μ σ F h.nonneg hrs hrt hst v]
  simp only [Modes.TriangleData.trunc, model,
    (mat_schur G μ F h.one h.nonneg h.mass h.second r).cut_eq,
    (mat_schur G μ F h.one h.nonneg h.mass h.second t).cut_eq,
    (mat_schur G μ F h.one h.nonneg h.mass h.first t).cut_eq]

end Entangled.Atom.Triangle
