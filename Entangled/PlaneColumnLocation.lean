module

public import Entangled.PlaneColumnImage

/-!
# Concatenating incident blocks in the mixed column estimate

Each vertex outside the row acts on at most one block. The joint
insertion into the Gram vanishes when the two vertices are in
different blocks, leaving only the polarized term.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid
open Spectral Matrix Finset

variable {V D I J : Type} [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Column.Words.join {a : D → ℝ} {F : V → Matrix D D ℝ} {d : V → D → ℝ}
    {A : Matrix D I ℝ} {B : Matrix D J ℝ} {z : V → I → ℝ} {y : V → J → ℝ}
    (h : Column.Words a F d A z) (g : Column.Words a F d B y) (hz : ∀ i, z i = 0 ∨ y i = 0) :
    Column.Words a F d (A.fromCols B) (fun i => Sum.elim (z i) (y i)) := by
  constructor
  · intro i
    rw [corr_join]
    rcases hz i with hi|hi
    · rw [hi, corr_zero, zero_add]
      rcases g.one i with he|⟨s,hs,hd,he⟩
      · exact Or.inl he
      exact Or.inr ⟨s,hs,fun u => (hd u).trans (dominated_right A B u),he⟩
    rw [hi, corr_zero, add_zero]
    rcases h.one i with he|⟨s,hs,hd,he⟩
    · exact Or.inl he
    exact Or.inr ⟨s,hs,fun u => (hd u).trans (dominated_block A B u),he⟩
  · intro i j hne
    have hu : Sum.elim (z i) (y i) * Sum.elim (z j) (y j) =
        Sum.elim (z i * z j) (y i * y j) := by
      funext u
      cases u <;> rfl
    rw [hu, corr_join]
    rcases hz i with hi|hi
    · rw [hi, zero_mul, corr_zero, zero_add]
      rcases g.pair i j hne with he|⟨s,hs,ht,hd,he⟩
      · exact Or.inl he
      exact Or.inr ⟨s,hs,ht,fun u => (hd u).trans (dominated_right A B u),he⟩
    rw [hi, zero_mul, corr_zero, add_zero]
    rcases h.pair i j hne with he|⟨s,hs,ht,hd,he⟩
    · exact Or.inl he
    exact Or.inr ⟨s,hs,ht,fun u => (hd u).trans (dominated_block A B u),he⟩

theorem Reference.join_words (R : Reference V D) (t : ℝ) (p : V → ℝ)
    (μ : D → ℝ) (ν : V → D → ℝ) (K : V → D → D → ℝ)
    (hμ : ∀ i, 0 < μ i) {v : I → V} {w : J → V}
    (hv : Function.Injective v) (hw : Function.Injective w) (hvw : ∀ i j, v i ≠ w j) :
    Column.Words (fun x => Real.sqrt (μ x)) (fun i => Atom.matrixOf μ (ν i) (K i)) (R.Z t p)
      ((massBlock μ (fun i => ν (v i)) (fun i => K (v i))).fromCols
        (massBlock μ (fun j => ν (w j)) (fun j => K (w j))))
      (fun k => Sum.elim (R.columnZ t p v k) (R.columnZ t p w k)) := by
  refine (R.star_words t p μ ν K hμ hv).join (R.star_words t p μ ν K hμ hw) ?_
  intro k
  by_cases hk : ∃ i, v i = k
  · obtain ⟨i,rfl⟩ := hk
    exact Or.inr (R.columnZ_absent t p (fun j => (hvw i j).symm))
  exact Or.inl (R.columnZ_absent t p (fun i he => hk ⟨i,he⟩))

end Entangled.ContinuousGrid
