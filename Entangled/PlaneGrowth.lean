module

public import Entangled.PlaneCharge

/-!
# Domination on a finite window

The sharp estimates in §4.3 are needed only for the excess term.
Here a common unquantified majorant may depend on the mesh, interval
and cutoffs. It is used solely to justify the integrations.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Transport.Model
open MeasureTheory Set Finset Filter
open scoped ENNReal

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D]
    (T : Model V D) {t K B : ℝ} {x : Space V}

structure Dominated (a : State V) (B : ℝ) : Prop where
  pos : 0 ≤ B
  first : ∀ i, |T.current i (a,a)| ≤ B
  second : ∀ i, |T.P a i| ≤ B
  hessian : ∀ i j, |T.Q a i j| ≤ B

structure Growth (a b : ℝ) where
  bound : State V → ℝ
  dominates : ∀ t p, 0 < t → T.Dominated (t,p) (bound (t,p))
  slices : ∀ t, 0 < t → Integrable (fun x : Space V =>
    bound (point T.L t x) * (shiftForce x.2 * shiftDensity T.β x.2))
  window : Integrable (fun p : ScaledPoint V =>
    bound (point T.L p.1 p.2) * (shiftForce p.2.2 * shiftDensity T.β p.2.2) / p.1)
    (scaledBase V a b)

omit [Fintype D] in
theorem current_le (h : T.Dominated (point T.L t x) B) (i : V) :
    |x.2 i * value T.L (T.current i) t x| ≤ shiftForce x.2 * B := by
  rw [abs_mul]
  exact mul_le_mul (coord_le_shiftForce _ _) (h.first _) (abs_nonneg _) (shiftForce_nonneg _)

omit [Fintype D] in
theorem excess_le_time (x : Space V) (t : ℝ) :
    |alongWeight T.energy (point T.L t x) (t,t • x.2)| ≤ T.excess t x :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)

omit [Fintype D] in
theorem excess_le_space (x : Space V) (t : ℝ) (i : V) :
    |alongWeight (T.current i) (point T.L t x) (T.spaceVector t i)| ≤
      T.excess t x + T.Q (point T.L t x) i i / 2 := by
  rw [← sub_le_iff_le_add]
  exact (le_max_left _ (0:ℝ)).trans ((single_le_sum (f := fun j =>
    max (|alongWeight (T.current j) (point T.L t x) (T.spaceVector t j)| -
      T.Q (point T.L t x) j j / 2) 0) (fun _ _ => le_max_right _ _) (mem_univ i)).trans
        (le_add_of_nonneg_left (abs_nonneg _)))

theorem rate_bound (ht : 0 < t) (hg : T.Good (point T.L t x))
    (h : T.Dominated (point T.L t x) B) (hα : ∀ i, |(T.R (point T.L t x)).α i| ≤ 2) :
    |t * T.rate t x| ≤ T.excess t x + (3 * Fintype.card V) * (shiftForce x.2 * B) := by
  have hb := h.pos
  have hm := le_mul_of_one_le_left hb (shiftForce_one x.2)
  rw [T.time_identity ht hg, add_assoc, ← sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add (T.excess_le_time x t) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _ : V, (2 * B + shiftForce x.2 * B)) (sum_le_sum fun i _ =>
    (abs_add_le _ _).trans (add_le_add ?_ (T.current_le h i))) ?_
  · rw [abs_mul]
    exact mul_le_mul (hα i) (h.second _) (abs_nonneg _) (by norm_num)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_comm 3, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)

theorem flow_bound (ht : 0 < t) (hg : T.Good (point T.L t x))
    (h : T.Dominated (point T.L t x) B) (hk : 0 ≤ K) (hv : ∀ i j, |T.vel i j| ≤ K) (i : V) :
    |T.spatial i t x + x.2 i * value T.L (T.current i) t x| ≤
      T.excess t x + (2 + (Fintype.card V + 1 : ℝ) * K) * (shiftForce x.2 * B) := by
  have hb := h.pos
  have hm := le_mul_of_one_le_left hb (shiftForce_one x.2)
  let a := point T.L t x
  have hq : |∑ j, T.vel i j * T.Q a i j| ≤ Fintype.card V * (K * B) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul (hv i j) (h.hessian i j) (abs_nonneg _) hk))
  have hp : |(T.R a).α i * T.P a i| ≤ K * B := by
    rw [← hg.matchP, abs_mul]
    exact mul_le_mul (hv i i) (h.second i) (abs_nonneg _) hk
  rw [T.space_identity ht hg i]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (T.excess_le_space x t i)
      ((abs_add_le _ _).trans (add_le_add hq hp)))) (T.current_le h i)).trans ?_)
  have hw := (le_abs_self _).trans (h.hessian i i)
  have hc := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (Fintype.card V + 1 : ℝ) * K)
  linarith only [hw, hm, hc, hb]

omit [Fintype D] in
theorem heat_bound (h : T.Dominated (point T.L t x) B)
    (hk : 0 ≤ K) (hv : ∀ i j, |T.vel i j| ≤ K) :
    |T.heat t x| ≤ (Fintype.card V * (1 + Fintype.card V * K) : ℝ) * (shiftForce x.2 * B) := by
  have hb := h.pos
  have hm := le_mul_of_one_le_left hb (shiftForce_one x.2)
  let N := (Fintype.card V : ℝ)
  let a := point T.L t x
  have hu (s : Finset V) (f : V → ℝ) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c) :
      |∑ j ∈ s, f j| ≤ N*c := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun j _ => hf j)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast card_le_univ s) hc
  have hd := hu univ (fun j => T.Q a j j) B hb (fun _ => h.hessian _ _)
  have hn : 0 ≤ N := by unfold N; positivity
  have hm' := hu (univ.erase T.r)
    (fun i => ∑ j ∈ (univ.erase T.r).erase i, T.vel i j * T.Q a i j) (N*(K*B))
    (by positivity) (fun i => hu _ _ (K*B) (by positivity) fun j =>
      (abs_mul _ _).trans_le (mul_le_mul (hv _ _) (h.hessian _ _) (abs_nonneg _) hk))
  unfold heat Column.heat
  refine (abs_add_le _ _).trans (le_trans (add_le_add (b := N * B) ?_ hm')
    (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity :
      0 ≤ (Fintype.card V * (1 + Fintype.card V * K) : ℝ)))))
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (half_le_self (abs_nonneg _)).trans hd
  · unfold N
    exact le_of_eq (by ring)

end Entangled.ContinuousGrid.Transport.Model
