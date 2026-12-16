module

public import Entangled.GridData
public import Entangled.GridReal
public import Entangled.AtomTriangle

/-!
# Reduction of Theorem 1 to two real finite estimates

These are the two configurations in Section 3. Each test uses one
distinguished edge, fixed across the tree. The first premise involves
the squared modulus of a single star. The second involves a triangle
with its exterior coordinates frozen inside each contraction. Both
premises remain to be established for arbitrary graphs.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open Finset Atom.Triangle
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} {q : ℕ}

namespace Data
variable (D : Data G q)

abbrev Label := Fin q × Fin (D.m+1)

def triLocal (r s t : V) (p : Path V q) : ℝ :=
  let η := μ G D.e D.U D.τ p
  let d := fun (i : V) (b : D.Label) => D.σ p i b.1
  let F := changed G D.e D.U D.τ p
  normalizer G D.e D.U D.τ p * ((Fintype.card D.Label : ℝ)⁻¹ ^ 3 *
    ∑ x, ‖rest G η d F r s t x‖ * ‖contraction G η d F r s t x‖)

def tri (r s t : V) := sumCost D.w D.N (D.triLocal r s t)

theorem via_triangle {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    D.cost ≤ D.tri r s t := by
  let : Nonempty (Fin q) := ⟨⟨0, by have := D.hq; omega⟩⟩
  unfold cost tri sumCost
  apply sum_le_sum
  intro n _
  apply level_mono D.law.nonneg
  intro p _
  dsimp only [triLocal]
  rw [form_changed G D.e D.U D.τ_pos, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (normalizer_pos G D.e D.U D.τ_pos p).le,
    Atom.Triangle.factor _ _ _ _ hrs hrt hst, norm_mul, norm_pow,
    norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos G D.e D.U D.τ_pos p).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_mul _ _).le)

end Data

/-- A row bound, weighted by the absolute distinguished kernel when
that kernel is disjoint from both selected vertices. -/
def Rows (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ D : Data G q, ∀ r ∈ D.P, ∀ s ∈ D.P, r ≠ s → ¬ Joined G r s →
    D.row r s ≤ D.target A C

/-- Estimate for real triangles with arbitrary exterior vertices. -/
def Triangles (G : Graph V E) (q : ℕ) (A C : ℝ) : Prop :=
  ∀ D : Data G q, ∀ r ∈ D.P, ∀ s ∈ D.P, ∀ t ∈ D.P,
    r ≠ s → r ≠ t → s ≠ t → Joined G r s → Joined G r t → Joined G s t →
    D.tri r s t ≤ D.target A C

theorem data_bound {A C : ℝ} (hR : Rows G q A C) (hT : Triangles G q A C) (D : Data G q) :
    D.cost ≤ D.target A C := by
  rcases selection_cases G D.P D.selected with
    ⟨r, hr, s, hs, hrs, h⟩ | ⟨r, hr, s, hs, t, ht, hrs, hrt, hst, a, b, c⟩
  · have h' : ¬Joined G s r := by
      rintro ⟨e, he⟩
      exact h ⟨e, (Set.pair_comm _ _).trans he⟩
    exact D.via_pair A C hrs h (hR D r hr s hs hrs h) (hR D s hs r hr hrs.symm h')
  · exact (D.via_triangle hrs hrt hst).trans (hT D r hr s hs t ht hrs hrt hst a b c)

theorem data_tests [Nonempty E] (hq : 2 ≤ q) {A C : ℝ}
    (h : ∀ D : Data G q, D.cost ≤ D.target A C) : RealTests G q A C := by
  intro P hP w hw σ hs hσ N k hNk m S hS U hU hZ hreal
  obtain ⟨e, _, he⟩ := Finset.exists_mem_eq_inf' univ_nonempty (areas S)
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_eq_sup' univ_nonempty (areas S)
  let D : Data G q := ⟨hq, P, hP, w, hw, σ, hs, hσ, N, k, hNk, m, rfl, S, hS,
    U, hU, hZ, hreal, e, f, fun i => he.symm.trans_le (inf'_le _ (mem_univ i)),
    fun i => (le_sup' _ (mem_univ i)).trans_eq hf⟩
  exact (h D).trans_eq (D.target_eq A C)

theorem theoremOne_of_cases (G : Graph V E) (q : ℕ) (p : E → ℝ)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hR : Rows G q A C) (hT : Triangles G q A C) :
    TheoremOne G q p := by
  have : Nonempty E := Fintype.card_pos_iff.mp (by have := G.many; omega)
  intro hq
  have tests := data_tests hq (data_bound hR hT)
  exact reduction G q p _ _ (by positivity) hC (real_reduction tests) hq

/-- Triangle-free graphs require only the row premise. -/
theorem theoremOne_no_triangle (G : Graph V E) (q : ℕ) (p : E → ℝ)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 < C) (hR : Rows G q A C)
    (ht : ∀ r s t, r ≠ s → r ≠ t → s ≠ t → Joined G r s → Joined G r t → ¬Joined G s t) :
    TheoremOne G q p :=
  theoremOne_of_cases G q p hA hC hR fun _ r _ s _ t _ hrs hrt hst a b c =>
    (ht r s t hrs hrt hst a b c).elim

end Entangled.Grid
