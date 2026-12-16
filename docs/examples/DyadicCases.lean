import Entangled.Grid
import Entangled.Star
import Entangled.ScalarMany

/-!
# Correlated digit laws on two three-edge graphs

Independent AI review examples for Theorem 1. Each graph uses one pair
of independent fair bits for all edges, as in the bipartite example in
§1.1. The input exponents are 2, 3 and 6. Only the last two edges have
selected vertices. Both estimates quantify over all admissible inputs.
-/

open Entangled MeasureTheory
noncomputable section
namespace CheckCases

def p : Fin 3 → ℝ := fun i => if i = 0 then 2 else if i = 1 then 3 else 6

lemma holder : Holder p := by
  constructor
  · intro i
    unfold p
    split_ifs <;> norm_num
  · norm_num [Fin.sum_univ_succ, p]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Push the uniform law on two bits forward to a digit vector. -/
def joint (d : Fin 2 × Fin 2 → Digit V 2) (_ : Path V 2) (s : Digit V 2) : ℝ :=
  ∑ z, if d z = s then (1:ℝ)/4 else 0

lemma joint_law (G : Graph V (Fin 3)) (d : Fin 2 × Fin 2 → Digit V 2)
    (hd : ∀ z i, (d z (G.left i), d z (G.right i)) = z) : Law G (joint d) := by
  constructor
  · intro t s
    exact Finset.sum_nonneg fun z _ => by split <;> norm_num
  · intro t
    unfold joint
    rw [Finset.sum_comm]
    norm_num
  · intro t i k
    unfold joint
    have hsplit (s : Digit V 2) : (if (s (G.left i), s (G.right i)) = k then
        (∑ z, if d z = s then (1:ℝ)/4 else 0) else 0) =
        ∑ z, if (s (G.left i), s (G.right i)) = k then
          if d z = s then (1:ℝ)/4 else 0 else 0 := by
      by_cases h : (s (G.left i), s (G.right i)) = k <;> simp [h]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have h (z : Fin 2 × Fin 2) :
        (∑ s : Digit V 2, if (s (G.left i), s (G.right i)) = k then
          if d z = s then (1:ℝ)/4 else 0 else 0) = if z = k then 1/4 else 0 := by
      rw [Finset.sum_eq_single (d z)]
      · simp [hd]
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    simp_rw [h]
    norm_num

def sig (P : Set V) [DecidablePred (· ∈ P)] (_ : Path V 2) (i : V) (r : Fin 2) : ℂ :=
  if i ∈ P ∧ r = 1 then -1 else 1

omit [Fintype V] [DecidableEq V] in
lemma signs (P : Set V) [DecidablePred (· ∈ P)] : Signs P (sig P) := by
  constructor
  · intro t i r
    unfold sig
    split <;> simp
  · intro t i h
    norm_num [Fin.sum_univ_succ, sig, h]
  · intro t i h r
    simp [sig, h]

/-- The center is the second endpoint of every edge, so this example
also tests transport by reversing the order of the endpoints. -/
def star : Graph (Option (Fin 3)) (Fin 3) where
  left i := some i
  right _ := none
  distinct _ := by simp
  simple := by
    intro i j h
    dsimp only at h
    have hh : some i ∈ ({some j, none} : Set (Option (Fin 3))) := by rw [← h]; simp
    simpa using hh
  incident x := by cases x with
    | none => exact ⟨0, .inr rfl⟩
    | some i => exact ⟨i,.inl rfl⟩
  many := by simp

/-- Three disjoint edges with the same pair of digits on every edge. -/
def matched : Graph (Fin 3 × Bool) (Fin 3) where
  left i := (i, false)
  right i := (i, true)
  distinct _ := by simp
  simple := by
    intro i j h
    dsimp only at h
    have hh : (i,false) ∈ ({(j,false), (j,true)} : Set (Fin 3 × Bool)) := by rw [← h]; simp
    simpa using hh
  incident x := by rcases x with ⟨i,b⟩; exact ⟨i, by cases b <;> simp⟩
  many := by simp

def starDigits (z : Fin 2 × Fin 2) : Digit (Option (Fin 3)) 2
  | none => z.2
  | some _ => z.1

def matchedDigits (z : Fin 2 × Fin 2) : Digit (Fin 3 × Bool) 2 := fun i =>
  if i.2 then z.2 else z.1

/-- Distinct leaf bits never occur under the star law. -/
lemma star_forbidden (t : Path (Option (Fin 3)) 2) (s : Digit (Option (Fin 3)) 2)
    (h : s (some 1) ≠ s (some 2)) : joint starDigits t s = 0 := by
  refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
  intro hz
  subst s
  exact h rfl

/-- Distinct first-endpoint bits never occur under the matching law. -/
lemma matching_forbidden (t : Path (Fin 3 × Bool) 2) (s : Digit (Fin 3 × Bool) 2)
    (h : s (1, false) ≠ s (2, false)) : joint matchedDigits t s = 0 := by
  refine Finset.sum_eq_zero fun z _ => ite_eq_right ?_
  intro hz
  subst s
  exact h rfl

abbrev starP : Set (Option (Fin 3)) := {i | i = some 1 ∨ i = some 2}
abbrev matchedP : Set (Fin 3 × Bool) := {i | i.1 ≠ 0}

lemma starP_ok : Selected star starP := by
  intro i hi
  have h₁ := hi (show some 1 ∈ starP by simp [starP])
  have h₂ := hi (show some 2 ∈ starP by simp [starP])
  simp [star] at h₁ h₂
  exact (by decide : (1 : Fin 3) ≠ 2) (h₁.trans h₂.symm)

lemma matchedP_ok : Selected matched matchedP := by
  intro i hi
  have h₁ := hi (show (1,false) ∈ matchedP by simp [matchedP])
  have h₂ := hi (show (2,false) ∈ matchedP by simp [matchedP])
  simp [matched] at h₁ h₂
  exact (by decide : (1 : Fin 3) ≠ 2) (h₁.trans h₂.symm)

lemma matched_estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ F, Inputs p F square →
    dyadic matched (joint matchedDigits) (sig matchedP) F ≤ ENNReal.ofReal C * normProduct p F square := by
  have hd : ∀ i j, i ≠ j →
      Disjoint ({matched.left i, matched.right i} : Set _) {matched.left j, matched.right j} := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp [matched] at hx hy
    grind
  obtain ⟨C,hC,H⟩ := dyadic_matching_all matched hd 2 p le_rfl holder
  have hw : Law matched (joint matchedDigits) := joint_law _ _ (by intro z i; rfl)
  exact ⟨C, hC, H matchedP matchedP_ok _ hw _ (signs matchedP)⟩

lemma star_law : Law star (joint starDigits) := joint_law _ _ (by intro z i; rfl)

lemma star_estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ F, Inputs p F square →
    dyadic star (joint starDigits) (sig starP) F ≤ ENNReal.ofReal C * normProduct p F square := by
  obtain ⟨C,hC,H⟩ := star_theorem star none (by intro i; simp [star]) 2 p le_rfl holder
  exact ⟨C,hC,H starP starP_ok _ star_law _ (signs starP)⟩

open Grid Set

omit [DecidableEq V] in
/-- On the two-by-two grid, every first-generation child has deterministic labels. -/
lemma label_on_child (d : Digit V 2) :
    ∀ᵐ x ∂boxMeasure [d], labels 1 x = d := by
  let μ (i : V) := cell (base [d] i) (width [d])
  have hm (i : V) : IsProbabilityMeasure (μ i) :=
    cell_probability _ (width_pos [d] le_rfl)
  have he (i : V) : ∀ᵐ x ∂boxMeasure [d], tag 1 (x i) = d i := by
    have hi : ∀ᵐ y ∂μ i, y ∈ Ico (base [d] i) (base [d] i + width [d]) :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem measurableSet_Ico)
    filter_upwards [(measurePreserving_eval μ i).quasiMeasurePreserving.ae hi] with x hx
    have hh : x i ∈ tag 1 ⁻¹' {d i} ∩ Ico 0 1 := by
      rw [tag_cell]
      simpa only [base, width, Nat.cast_one, Nat.cast_ofNat, zero_add,
        show (1:ℝ)+1 = 2 by norm_num, add_div, mul_one_div] using hx
    exact hh.1
  filter_upwards [ae_all_iff.mpr he] with x hx
  exact funext hx

/-- The selected leaf inputs equal their signs, so the root value should be one. -/
def table (e : Fin 3) (a : Fin 2 × Fin 2) := sig starP [] (some e) a.1

lemma root_value : Grid.form star (sig starP) 1 table [] = 1 := by
  let f (a : Digit (Option (Fin 3)) 2) := ∏ e, table e (a (some e), a none)
  have he (d : Digit (Option (Fin 3)) 2) :
      (∑ a : _ → Fin (1+1), (∏ i, mass 1 [d] i (a i)) • f a) *
        ∏ i, sig starP [] i (d i) = 1 := by
    have := box_probability le_rfl [d]
    rw [← integral_labels le_rfl, integral_congr_ae (g := fun _ => f d)
      (by filter_upwards [label_on_child d] with x hx; rw [hx])]
    simp only [integral_const, probReal_univ, one_smul, Fintype.prod_option]
    rw [show sig starP [] none (d none) = 1 by simp [sig, starP], one_mul]
    unfold f table
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro e _
    unfold sig
    split <;> simp
  change _ • (∑ d : Digit (Option (Fin 3)) 2, (∑ a, (∏ i, mass 1 [d] i (a i)) • f a) *
    ∏ i, sig starP [] i (d i)) = _
  simp_rw [he]
  simp [Digit]

/-- For constant inputs, the true local product measure gives zero. -/
lemma root_zero : Grid.form star (sig starP) 1 (fun _ _ => 1) [] = 0 := by
  let f : Digit (Option (Fin 3)) 2 → ℂ := fun _ => 1
  have he (d : Digit (Option (Fin 3)) 2) :
      (∑ a : _ → Fin (1+1), (∏ i, mass 1 [d] i (a i)) • f a) = 1 := by
    have := box_probability le_rfl [d]
    rw [← integral_labels le_rfl]
    simp [f]
  unfold Grid.form
  simp only [Finset.prod_const_one]
  unfold f at he
  simp_rw [he]
  rw [edge_cancel star starP starP_ok (sig starP) (signs starP) [] 0 (fun _ => 1)
    (fun _ _ => rfl), smul_zero]

/-- Using the transition law inside the root instead gives one for the same
mask. Thus this example detects a swap of the two averaging conventions. -/
lemma wrong_average :
    (∑ d, joint starDigits [] d • ∏ i, sig starP [] i (d i)) = 1 := by
  have he (z : Fin 2 × Fin 2) : (∏ i, sig starP [] i (starDigits z i)) = 1 := by
    simp [Fintype.prod_option, Fin.prod_univ_succ, starP, sig, starDigits]
    split <;> simp
  unfold joint
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul, he, -Fintype.prod_option]

#print axioms CheckCases.matched_estimate
#print axioms CheckCases.star_estimate
#print axioms CheckCases.root_value
#print axioms CheckCases.root_zero
#print axioms CheckCases.wrong_average

end CheckCases
