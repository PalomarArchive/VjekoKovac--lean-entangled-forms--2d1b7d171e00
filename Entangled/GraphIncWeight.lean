module

public import Entangled.GraphIncScale

/-!
# Marginals and the weighted diagonal in the high modes

When the third edge is distinguished, Schur bounds its normalized
operator by B/K. When the edge goes to an outside coordinate, exactly
one factor of its modulus is charged to that coordinate's marginal.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle.Local

open Finset Matrix Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    {G : Graph V E} {e : E} {r s t : V} {K B : ℝ} (d : Local G e D K B)

omit [Fintype V] in
theorem normal_schur (hr : touch G r e) (ht : touch G t e) (hrt : r ≠ t) :
    Modes.Schur (mat G d.μ d.normal r t) (B/K) := by
  have hk := zero_lt_one.trans_le d.size
  have hb := zero_le_one.trans d.one
  have hdiv (a c : D) : link G d.normal r t a c =
      (if G.left e = r then d.F e (a,c) else d.F e (c,a)) / K := by
    rw [link_eq G d.normal hrt e hr ht]
    split <;> simp only [normal, ite_true]
  refine matrix_schur _ _ (d.nonneg _) (d.nonneg _) _ (div_nonneg hb hk.le) ?_ ?_
  · intro a
    simp only [hdiv, abs_div, abs_of_pos hk, div_mul_eq_mul_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    rcases ends G hrt e hr ht with ⟨hl,hu⟩|⟨hl,hu⟩
    · simpa only [ite_eq_left hl, hu, mul_comm] using d.row a
    · simpa only [hl, ite_eq_right hrt.symm, mul_comm] using d.col a
  · intro c
    simp only [hdiv, abs_div, abs_of_pos hk, div_mul_eq_mul_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hk.le
    rcases ends G hrt e hr ht with ⟨hl,hu⟩|⟨hl,hu⟩
    · simpa only [hl, ite_true, mul_comm] using d.col c
    · have h : G.left e ≠ r := hl ▸ hrt.symm
      simpa only [ite_eq_right h, hu, mul_comm] using d.row c

/-- This is one for an internal edge, and |S(a,k)| for an external edge. -/
def incWeight (r s t : V) (u : (V → D) × D) (a : D) :=
  |incident G d.F r s t u.1 a e|

omit [Fintype V] in
theorem incWeight_le (r s t : V) (u : (V → D) × D) (a : D) :
    d.incWeight r s t u a ≤ K := by
  unfold incWeight incident
  split
  · exact d.upper _
  rw [abs_one]
  exact d.size

omit [Fintype V] in
theorem incWeight_mask (r s t : V) (u : (V → D) × D) (a : D) :
    |multiplier G d.σ d.F r s t (update u.1 r u.2) a| ≤ d.incWeight r s t u a := by
  classical
  rw [multiplier, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (d.mult r a)).trans ?_
  rw [← mul_prod_erase _ _ (mem_univ e), abs_mul]
  have hi : incident G d.F r s t (update u.1 r u.2) a e = incident G d.F r s t u.1 a e := by
    simp only [incident, update_idem]
  rw [hi]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro f hf
  unfold incident
  split
  · exact d.other f (mem_erase.mp hf).1 _
  exact le_of_eq abs_one

def incU (r s t : V) (u : (V → D) × D) (b : D) :=
  ∏ f, incident G d.normal s r t (update u.1 r u.2) b f

omit [Fintype V] in
theorem incU_bound (r s t : V) (u : (V → D) × D) (b : D) :
    |d.incU r s t u b| ≤ 1 :=
  product_bound _ (incident_bound G d.normal (d.normal_bound s) _ _ _ _)

variable [Nonempty D]

theorem incWeight_marginal (hr : touch G r e) (hs : ¬ touch G s e) (t : V) (a : D) :
    (∑ x, leftMass d.μ r s t r x * |incident G d.F r s t x a e|) ≤ B ^ Fintype.card V := by
  by_cases ht : touch G t e
  · simpa [incident, ht] using d.inside_left_mass r s t
  simp only [incident, hr, hs, ht, not_false_eq_true, and_self, ite_true, edgeVal]
  rcases hr with h|h
  · have h' : G.right e ≠ r := fun hv => G.distinct e (h.trans hv.symm)
    have hu : ¬ (G.right e = r ∨ G.right e = s ∨ G.right e = t) :=
      fun hv => hv.elim h' (fun hst => hst.elim (fun h => hs (.inr h)) (fun h => ht (.inr h)))
    simp only [update_of_ne h', h, update_self]
    refine marginal_le d.μ d.one d.nonneg d.mass h' (fun c => |d.F e (a,c)|)
      (fun _ => abs_nonneg _) ?_
    simpa only [ρ, ite_eq_right hu] using d.row a
  · have h' : G.left e ≠ r := fun hv => G.distinct e (hv.trans h.symm)
    have hu : ¬ (G.left e = r ∨ G.left e = s ∨ G.left e = t) :=
      fun hv => hv.elim h' (fun hst => hst.elim (fun h => hs (.inl h)) (fun h => ht (.inl h)))
    simp only [update_of_ne h', h, update_self]
    refine marginal_le d.μ d.one d.nonneg d.mass h' (fun c => |d.F e (c,a)|)
      (fun _ => abs_nonneg _) ?_
    simpa only [ρ, ite_eq_right hu] using d.col a

theorem incWeight_sum (hr : touch G r e) (hs : ¬ touch G s e) (t : V) (a b : D) :
    (∑ u : (V → D) × D, d.incWeight r s t u a * ((leftMass d.μ r s t r u.1 *
        ρ d.μ r s t r u.2) * d.incU r s t u b ^ 2)) ≤ cap V B := by
  have hb := zero_le_one.trans d.one
  refine le_trans (b := ∑ u : (V → D) × D, (leftMass d.μ r s t r u.1 *
    |incident G d.F r s t u.1 a e|) * ρ d.μ r s t r u.2) ?_ ?_
  · refine sum_le_sum fun u _ => ?_
    have hl := leftMass_nonneg _ d.nonneg r s t r u.1
    have hu := rho_nonneg _ d.nonneg r s t r u.2
    have hx : d.incU r s t u b ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (d.incU_bound r s t u b) 2
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg hl hu) hx)
      (abs_nonneg _)) ?_
    unfold incWeight
    exact le_of_eq (by ring)
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, d.inside_right_mass r s t, mul_one]
    rw [cap, pow_succ]
    exact (d.incWeight_marginal hr hs t a).trans
      (le_mul_of_one_le_right (pow_nonneg hb _) d.one)

end Entangled.Atom.Triangle.Local
