module

public import Entangled.GridMatrix
public import Entangled.GridTriangleSum

/-!
# Absorbing the exterior triangle in the vertex estimates

The regularizations here are explicit. A bound with the logarithmic
dependence of (2.6) for the corresponding star energies implies a single
restricted estimate whenever the distinguished edge misses the triangle.
The last reduction leaves the row estimates, these star estimates and
the two incident positions of the distinguished edge.
-/

@[expose] public noncomputable section
namespace Entangled.Grid
open Atom.Triangle Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} {q : ℕ}

namespace Data
variable (D : Data G q)

def regularization (n : ℕ) : ℝ := ((1/2)^n / 2)^2 / D.K

theorem regularization_bounds (n : ℕ) :
    0 < D.regularization n ∧ D.regularization n ≤ 1/2 ∧
    D.K * D.regularization n ≤ ((1/2)^n / 2)^2 := by
  have hk := D.two_le_K
  have hp := zero_lt_two.trans_le hk
  unfold regularization
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_, (mul_div_cancel₀ _ hp.ne').le⟩
  have hn : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ho : (0:ℝ) ≤ (1/2)^n := by positivity
  nlinarith

theorem regularization_log (n : ℕ) :
    D.H + Real.log (2 / D.regularization n) ≤ 6 * (D.H + n) := by
  have ht := D.τ_pos
  have he : 2 / D.regularization n =
      (2:ℝ)^(2*n+3) * (2/D.τ)^2 := by
    unfold regularization K
    rw [Nat.mul_comm 2 n, pow_add, pow_mul, one_div, inv_pow]
    field_simp
    ring
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  change D.H + ((2 * (n:ℝ) + 3) * Real.log 2 + 2 * D.H) ≤ _
  nlinarith [D.one_le_H, Nat.cast_nonneg (α := ℝ) n]

def exteriorFactor (k : ℕ) : ℝ :=
  32 * (6:ℝ)^k * ∑' n, Entangled.Triangle.geom k n

theorem exteriorFactor_nonneg (k : ℕ) : 0 ≤ exteriorFactor k :=
  mul_nonneg (by positivity) (tsum_nonneg fun n => by unfold Entangled.Triangle.geom; positivity)

theorem exterior_from_log {r s t : V} (ha : Apart G D.e r s t)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      sumCost D.w D.N (fun p => D.M p * (D.exterior ha p).stars δ) ≤
        A * areas D.S D.e * (D.H + Real.log (2/δ))^k) :
    D.cost ≤ D.target (exteriorFactor k * A) k := by
  have hm := D.pos D.e
  have hR : 0 ≤ A * areas D.S D.e * 6^k := by positivity
  refine (D.exterior_estimate ha hrs hrt hst hR D.one_le_H k D.regularization
    (fun n => (D.regularization_bounds n).1)
    (fun n => (D.regularization_bounds n).2.2) ?_).trans_eq ?_
  swap
  · unfold target exteriorFactor
    rw [Real.rpow_natCast]
    ring
  · intro n
    obtain ⟨h,h',_⟩ := D.regularization_bounds n
    refine (hs _ h h').trans ?_
    have hl := Real.log_nonneg ((one_le_div h).mpr (show D.regularization n ≤ 2 by linarith))
    rw [mul_assoc (A * areas D.S D.e), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg
      (zero_le_one.trans D.one_le_H) hl) (D.regularization_log n) k) (by positivity)

theorem target_mono {A B C : ℝ} (h : A ≤ B) :
    D.target A C ≤ D.target B C :=
  mul_le_mul_of_nonneg_right h (mul_nonneg (D.pos _).le (Real.rpow_nonneg
    (zero_le_one.trans D.one_le_H) _))

end Data

def ExteriorStars (G : Graph V E) (q : ℕ) (A : ℝ) (k : ℕ) : Prop :=
  ∀ D : Data G q, ∀ r ∈ D.P, ∀ s ∈ D.P, ∀ t ∈ D.P,
    r ≠ s → r ≠ t → s ≠ t → Joined G r s → Joined G r t → Joined G s t →
    ∀ ha : Apart G D.e r s t, ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      sumCost D.w D.N (fun p => D.M p * (D.exterior ha p).stars δ) ≤
        A * areas D.S D.e * (D.H + Real.log (2/δ))^k

def IncidentMatrices (G : Graph V E) (q : ℕ) (A : ℝ) (k : ℕ) : Prop :=
  ∀ D : Data G q, ∀ r ∈ D.P, ∀ s ∈ D.P, ∀ t ∈ D.P,
    r ≠ s → r ≠ t → s ≠ t → Joined G r s → Joined G r t → Joined G s t →
    ¬ Apart G D.e r s t →
    sumCost D.w D.N (D.matrixCost r s t) ≤ D.target A k

theorem theoremOne_of_vertex_tests (G : Graph V E) (q : ℕ) (p : E → ℝ)
    {A : ℝ} {k : ℕ} (hA : 0 ≤ A) (hk : 0 < k)
    (hR : Rows G q A k) (hS : ExteriorStars G q A k) (hI : IncidentMatrices G q A k) :
    TheoremOne G q p := by
  have : Nonempty E := Fintype.card_pos_iff.mp (by have := G.many; omega)
  let B := Data.exteriorFactor k * A
  have hB : 0 ≤ B := mul_nonneg (Data.exteriorFactor_nonneg _) hA
  intro hq
  have ht : ∀ D : Data G q, D.cost ≤ D.target (A+B) k := by
    intro D
    rcases selection_cases G D.P D.selected with
      ⟨r, hr, s, hs, hrs, h⟩ | ⟨r, hr, s, hs, t, ht, hrs, hrt, hst, a, b, c⟩
    · have h' : ¬Joined G s r := by
        rintro ⟨e, he⟩
        exact h ⟨e, (Set.pair_comm _ _).trans he⟩
      exact (D.via_pair A k hrs h (hR D r hr s hs hrs h) (hR D s hs r hr hrs.symm h')).trans
        (D.target_mono (le_add_of_nonneg_right hB))
    by_cases ha : Apart G D.e r s t
    · exact (D.exterior_from_log ha hrs hrt hst k hA
        (hS D r hr s hs t ht hrs hrt hst a b c ha)).trans
        (D.target_mono (le_add_of_nonneg_left hA))
    · have h := hI D r hr s hs t ht hrs hrt hst a b c ha
      rw [funext (D.matrixCost_eq r s t)] at h
      exact ((D.via_triangle hrs hrt hst).trans h).trans (D.target_mono (le_add_of_nonneg_right hB))
  exact reduction G q p _ _ (by positivity) (by positivity : 0 < (k:ℝ))
    (real_reduction (data_tests hq ht)) hq

end Entangled.Grid
