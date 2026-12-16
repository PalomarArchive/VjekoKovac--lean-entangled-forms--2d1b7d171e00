module

public import Entangled.AtomSplit

/-!
# Exact extraction of a finite triangle

The triangle vertices are r, s and t (a, b and c in the paper).
The edge matrices have orders (s,r), (s,t) and (r,t). Each original edge
input is evaluated in its given order. The proof works over both ℂ and ℝ.
When a side is absent its kernel is the constant one.
-/

@[expose] public noncomputable section
namespace Entangled.Atom.Triangle

open Finset Function

variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable (G : Graph V E) (μ : V → D → ℝ) (σ : V → D → K) (F : E → D × D → K)

def touch (r : V) (e : E) : Prop := G.left e = r ∨ G.right e = r

instance (r : V) (e : E) : Decidable (touch G r e) := by unfold touch; infer_instance

def edgeVal (x : V → D) (e : E) : K := F e (x (G.left e), x (G.right e))

def side (r s : V) (a b : D) (e : E) : K :=
  if touch G r e ∧ touch G s e then
    (if G.left e = r then F e (a,b) else F e (b,a)) else 1

/-- All edge factors joining a given pair. Simplicity implies there is
at most one nontrivial factor in this product. -/
def link (r s : V) (a b : D) : K := ∏ e, side G F r s a b e

/-- A factor at vertex r involving precisely one triangle coordinate. -/
def incident (r s t : V) (x : V → D) (a : D) (e : E) : K :=
  if touch G r e ∧ ¬ touch G s e ∧ ¬ touch G t e then
    edgeVal G F (update x r a) e else 1

/-- Vertex multiplier and all edges joining r to the exterior. -/
def multiplier (r s t : V) (x : V → D) (a : D) : K :=
  σ r a * ∏ e, incident G F r s t x a e

def away (r s t : V) (x : V → D) (e : E) : K :=
  if touch G r e ∨ touch G s e ∨ touch G t e then 1 else edgeVal G F x e

/-- Outside factors do not use any of the three free coordinates. -/
def rest (r s t : V) (x : V → D) : K :=
  (∏ i, if i = r ∨ i = s ∨ i = t then 1
        else algebraMap ℝ K (μ i (x i)) * σ i (x i)) *
  ∏ e, away G F r s t x e

/-- Local integrand in the order b,c,a, chosen for the matrix pairing.
The outer average will be over all remaining variables. -/
def contraction (r s t : V) (x : V → D) : K :=
  ∑ b, ∑ c, ∑ a,
    (algebraMap ℝ K (μ r a) * multiplier G σ F r s t x a) *
    (algebraMap ℝ K (μ s b) * multiplier G σ F s r t x b) *
    (algebraMap ℝ K (μ t c) * multiplier G σ F t r s x c) *
    link G F s r b a * link G F s t b c * link G F r t a c

omit [Fintype V] [DecidableEq V] in
theorem ends {r s : V} (hrs : r ≠ s) (e : E) (hr : touch G r e) (hs : touch G s e) :
    (G.left e = r ∧ G.right e = s) ∨ (G.left e = s ∧ G.right e = r) := by
  rcases hr with a|a <;> rcases hs with b|b
  · exact (hrs (a.symm.trans b)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact (hrs (a.symm.trans b)).elim

omit [Fintype V] [DecidableEq V] in
theorem unique_side {r s : V} (hrs : r ≠ s) (e f : E) (hr : touch G r e) (hs : touch G s e)
    (hr' : touch G r f) (hs' : touch G s f) : e = f := by
  apply G.simple
  change ({G.left e, G.right e} : Set V) = {G.left f, G.right f}
  rcases ends G hrs e hr hs with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases ends G hrs f hr' hs' with ⟨c,d⟩|⟨c,d⟩ <;>
      rw [a,b,c,d] <;> exact Set.pair_comm _ _

omit [Fintype V] [Fintype D] [CharZero K] [Algebra ℝ K] in
theorem link_eq {r s : V} (hrs : r ≠ s) (e : E) (hr : touch G r e) (hs : touch G s e)
    (a b : D) :
    link G F r s a b = if G.left e = r then F e (a,b) else F e (b,a) := by
  classical
  unfold link
  rw [prod_eq_single_of_mem e (mem_univ e), side, ite_eq_left (And.intro hr hs)]
  intro f _ hne
  exact ite_eq_right (fun h => hne (unique_side G hrs f e h.1 h.2 hr hs))

omit [Fintype V] [Fintype D] [CharZero K] [Algebra ℝ K] in
theorem side_val {r s : V} (hrs : r ≠ s) (x : V → D) (e : E)
    (hr : touch G r e) (hs : touch G s e) :
    side G F r s (x r) (x s) e = edgeVal G F x e := by
  unfold side edgeVal
  rw [ite_eq_left (And.intro hr hs)]
  rcases ends G hrs e hr hs with ⟨a,b⟩|⟨a,b⟩
  · simp [a,b]
  · simp [a,b,hrs.symm]

omit [Fintype V] [Fintype D] [CharZero K] [Algebra ℝ K] [Field K] in
theorem val_away (x : V → D) (r : V) (a : D) (e : E) (h : ¬ touch G r e) :
    edgeVal G F (update x r a) e = edgeVal G F x e := by
  rw [edgeVal, update_of_ne (show G.left e ≠ r from fun he => h (.inl he)),
    update_of_ne (show G.right e ≠ r from fun he => h (.inr he))]
  rfl

omit [Fintype V] [Fintype D] [CharZero K] [Algebra ℝ K] in
private theorem edge_factor {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) (a b c : D) :
    (∏ e, edgeVal G F (update (update (update x s b) t c) r a) e) =
      (∏ e, incident G F r s t x a e) * (∏ e, incident G F s r t x b e) *
      (∏ e, incident G F t r s x c e) * link G F s r b a *
      link G F s t b c * link G F r t a c * ∏ e, away G F r s t x e := by
  unfold link
  simp only [← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  let y := update (update (update x s b) t c) r a
  have yr : y r = a := by simp [y]
  have ys : y s = b := by simp [y,hrs.symm,hst]
  have yt : y t = c := by simp [y,hrt.symm]
  by_cases hr : touch G r e
  · by_cases hs : touch G s e
    · have ht : ¬ touch G t e := by
        rcases ends G hrs e hr hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [touch,h₁,h₂,hrt,hst]
      have he := side_val G F hrs.symm y e hs hr
      rw [yr,ys] at he
      rw [he]
      simp [incident, away, hr, hs, ht, y, side]
    by_cases ht : touch G t e
    · have he := side_val G F hrt y e hr ht
      rw [yr,yt] at he
      rw [he]
      simp [incident, away, hr, hs, ht, y, side]
    rw [update_comm hrt.symm, val_away G F _ t _ e ht, update_comm hrs.symm,
      val_away G F _ s _ e hs]
    simp [incident, away, side, hr,hs,ht]
  by_cases hs : touch G s e
  · by_cases ht : touch G t e
    · have he := side_val G F hst y e hs ht
      rw [ys,yt] at he
      rw [he]
      simp [incident, away, hr, hs, ht, y, side]
    rw [val_away G F _ r _ e hr, val_away G F _ t _ e ht]
    simp [incident, away, side, hr,hs,ht]
  by_cases ht : touch G t e
  · rw [val_away G F _ r _ e hr, update_comm hst, val_away G F _ s _ e hs]
    simp [incident, away, side, hr,hs,ht]
  rw [val_away G F _ r _ e hr, val_away G F _ t _ e ht, val_away G F _ s _ e hs]
  simp [incident, away, side, hr,hs,ht]

omit [Fintype D] [CharZero K] in
private theorem vertex_factor {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (x : V → D) (a b c : D) :
    (∏ i, algebraMap ℝ K (μ i (update (update (update x s b) t c) r a i)) *
      σ i (update (update (update x s b) t c) r a i)) =
    (algebraMap ℝ K (μ r a) * σ r a) * (algebraMap ℝ K (μ s b) * σ s b) *
    (algebraMap ℝ K (μ t c) * σ t c) *
      ∏ i, if i = r ∨ i = s ∨ i = t then 1
        else algebraMap ℝ K (μ i (x i)) * σ i (x i) := by
  have he (j : V) (c : K) : c = ∏ i : V, if i = j then c else 1 := by simp
  rw [he r (algebraMap ℝ K (μ r a) * σ r a), he s (algebraMap ℝ K (μ s b) * σ s b),
    he t (algebraMap ℝ K (μ t c) * σ t c), ← prod_mul_distrib,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hr : i = r
  · subst i; simp [hrs,hrt]
  by_cases hs : i = s
  · subst i; simp [hrs.symm,hst]
  by_cases ht : i = t
  · subst i; simp [hrt.symm,hst.symm]
  simp [hr,hs,ht]

/-- The factor 1/card(D)^3 compensates for the three unused coordinates
of each outer assignment. The result uses the original argument order
on all edges and holds without any cancellation or size assumptions. -/
theorem factor_field [Nonempty D] {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    (∑ x : V → D, (∏ i, algebraMap ℝ K (μ i (x i)) * σ i (x i)) *
      ∏ e, F e (x (G.left e), x (G.right e))) =
    (Fintype.card D : K)⁻¹ ^ 3 *
      ∑ x, rest G μ σ F r s t x * contraction G μ σ F r s t x := by
  rw [split_three_field s t r]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro x _
  simp only [contraction, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  rw [vertex_factor μ σ hrs hrt hst]
  have he := edge_factor G F hrs hrt hst x a b c
  unfold edgeVal at he
  rw [he]
  unfold rest multiplier
  ac_rfl

/-- Decomposition of the complex-valued graph sum. -/
theorem factor [Nonempty D] (G : Graph V E) (μ : V → D → ℝ)
    (σ : V → D → ℂ) (F : E → D × D → ℂ)
    {r s t : V} (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    total G μ σ F =
      (Fintype.card D : ℂ)⁻¹ ^ 3 *
      ∑ x, rest G μ σ F r s t x * contraction G μ σ F r s t x :=
  factor_field G μ σ F hrs hrt hst

end Entangled.Atom.Triangle
