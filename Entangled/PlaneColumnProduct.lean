module

public import Entangled.PlaneColumnChain
public import Entangled.PlaneIBPPair

/-!
# Domination of one bounded product by a transverse pair

Every term retains both root masses of any one arm when the row
and the selected column have nonexterior labels. The other root
masses are bounded by one.
-/

@[expose] public noncomputable section
namespace Entangled.ContinuousGrid.Column
open Spectral Matrix Finset Real
open scoped Matrix.Norms.Elementwise

variable {V I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {n m : ℕ} {t C : ℝ} {p : V → ℝ} {r : V} {v : I → V}

def productSize (I : Type) [Fintype I] (C : ℝ) :=
  4 * (4 * C * 1) * (4^Fintype.card I * C^Fintype.card I)

omit [DecidableEq I] in
theorem productSize_nonneg (I : Type) [Fintype I] (hc : 0 ≤ C) :
    0 ≤ productSize I C := by unfold productSize; positivity

theorem pair_le_one (n m : ℕ) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    boundedPair n m t x y ≤ 1 := by
  let h := enlargedMass_nonneg n m ht
  have le (p : ℝ) : ∑ i ∈ univ.erase 0, enlargedMass n m t p i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h p i)).trans_eq
      (enlargedMass_sum n m ht p)
  unfold boundedPair
  simp_rw [← mul_sum, ← sum_mul]
  exact (mul_le_of_le_one_right (sum_nonneg fun i _ => h x i) (le y)).trans (le x)

theorem pair_root (n m : ℕ) {t : ℝ} (ht : 0 < t) (u v : ℝ)
    {x y : Fin (m+2)} (hx : x ≠ 0) (hy : y ≠ 0) :
    √(enlargedMass n m t u x) * √(enlargedMass n m t v y) ≤
      √(boundedPair n m t u v) := by
  let h := enlargedMass_nonneg n m ht
  rw [← sqrt_mul (h u x)]
  apply sqrt_le_sqrt
  refine le_trans (b := ∑ b ∈ univ.erase 0, enlargedMass n m t u x * enlargedMass n m t v b)
    (single_le_sum (f := fun b => enlargedMass n m t u x * enlargedMass n m t v b)
      (fun i _ => mul_nonneg (h _ _) (h _ _)) (mem_erase.mpr ⟨hy,mem_univ _⟩)) ?_
  exact single_le_sum (f := fun a => ∑ b ∈ univ.erase 0, enlargedMass n m t u a *
    enlargedMass n m t v b) (fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h _ _) (h _ _))
      (mem_erase.mpr ⟨hx,mem_univ _⟩)

def Roots (n m : ℕ) (t : ℝ) (p : V → ℝ) (C : ℝ)
    (X : ℝ → ℝ → V → Fin (m+2) → ℝ) : Prop :=
  ∀ i x, Jet (fun s u => √(X s u i x)) (C * √(enlargedMass n m t (p i) x))

variable {X : ℝ → ℝ → V → Fin (m+2) → ℝ} (ht : 0 < t) (hc : 0 ≤ C)
    (hx : Roots n m t p C X) {F : I → Fin (m+2) → Fin (m+2) → ℝ}
    (hf : ∀ i x y, |F i x y| ≤ 1)

omit [DecidableEq I] in
include hx hf in
theorem product_entry (r : V) (v : I → V) (x : Fin (m+2)) (y : I → Fin (m+2)) :
    Jet (fun s u => massBlock (X s u r) (fun i => X s u (v i)) F x y)
      (productSize I C * (√(enlargedMass n m t (p r) x) *
        ∏ i, √(enlargedMass n m t (p (v i)) (y i)))) := by
  have ho : |∏ i, F i x (y i)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => hf i _ _
  have hp := Jet.prod univ (fun i s u => √(X s u (v i) (y i)))
    (fun i => C * √(enlargedMass n m t (p (v i)) (y i))) (fun i => hx _ _)
  refine (((hx r x).mul ((Jet.const _).mono ho)).mul hp).mono (le_of_eq ?_)
  rw [prod_mul_distrib, prod_const, card_univ]
  unfold productSize
  ring

include ht in
private theorem root_le_one (n m : ℕ) (x : ℝ) (i : Fin (m+2)) :
    √(enlargedMass n m t x i) ≤ 1 := by
  refine (sqrt_le_sqrt ?_).trans_eq sqrt_one
  exact (single_le_sum (f := enlargedMass n m t x)
    (fun i _ => enlargedMass_nonneg n m ht x i) (mem_univ i)).trans_eq (enlargedMass_sum n m ht x)

include ht hx hf hc in
theorem product_jet_noedge (r : V) (v : I → V) :
    Jet (fun s u => massBlock (X s u r) (fun i => X s u (v i)) F) (productSize I C) := by
  have hp := productSize_nonneg I hc
  refine Jet.matrix hp fun x y => (product_entry hx hf r v x y).mono
    (mul_le_of_le_one_right hp ?_)
  exact (mul_le_of_le_one_right (sqrt_nonneg _) (prod_le_one₀ (fun _ _ => sqrt_nonneg _)
    (fun i _ => root_le_one ht n m _ _))).trans (root_le_one ht n m _ _)

include ht hx hf hc in
theorem product_jet (r : V) (v : I → V)
    (i : I) (hl : ∀ b, F i 0 b = 0) (hr : ∀ a, F i a 0 = 0) :
    Jet (fun s u => massBlock (X s u r) (fun j => X s u (v j)) F)
      (productSize I C * √(boundedPair n m t (p r) (p (v i)))) := by
  have hp := productSize_nonneg I hc
  have hb := mul_nonneg hp (sqrt_nonneg (boundedPair n m t (p r) (p (v i))))
  refine Jet.matrix hb fun x y => ?_
  by_cases hxy : x = 0 ∨ y i = 0
  · have hz : (∏ j, F j x (y j)) = 0 := prod_eq_zero (mem_univ i) (by
      rcases hxy with h|h
      · rw [h,hl]
      rw [h,hr])
    simp only [massBlock, Matrix.of_apply, hz, mul_zero, zero_mul]
    exact (Jet.const 0).mono (by simpa using hb)
  push Not at hxy
  refine (product_entry hx hf r v x y).mono (mul_le_mul_of_nonneg_left ?_ hp)
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    (prod_le_one₀ (fun _ _ => sqrt_nonneg _) (fun _ _ => root_le_one ht n m _ _))).trans
      (pair_root n m ht _ _ hxy.1 hxy.2)

variable {a b d : ℝ} {M : ℝ → ℝ → Matrix (Fin (m+2)) I ℝ}
    {N : ℝ → ℝ → Matrix (Fin (m+2)) J ℝ}

omit [DecidableEq I] [DecidableEq J] in
theorem Jet.join (hM : Jet M a) (hN : Jet N b) (ha : a ≤ d) (hb : b ≤ d) :
    Jet (fun s u => (M s u).fromCols (N s u)) d := by
  obtain ⟨D,E,H,hD,hE,hH,h₁,h₂,h₃,h₄⟩ := hM
  obtain ⟨P,Q,T,hP,hQ,hT,h₅,h₆,h₇,h₈⟩ := hN
  refine Jet.matrix ((norm_nonneg _).trans (h₁.trans ha)) ?_
  have h (i : Fin (m+2)) (j : I) : Jet (fun s u => M s u i j) d := by
    let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    exact ⟨_,_,_,L.hasFDerivAt.comp_hasDerivAt 0 hD,
      hE.mono fun _ he => L.hasFDerivAt.comp_hasDerivAt 0 he, L.hasFDerivAt.comp_hasDerivAt 0 hH,
      (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₁.trans ha),
      (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₂.trans ha),
      (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₃.trans ha),
      (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₄.trans ha)⟩
  rintro i (j|j)
  · exact h i j
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  exact ⟨_,_,_,L.hasFDerivAt.comp_hasDerivAt 0 hP,
    hQ.mono fun _ he => L.hasFDerivAt.comp_hasDerivAt 0 he, L.hasFDerivAt.comp_hasDerivAt 0 hT,
    (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₅.trans hb),
    (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₆.trans hb),
    (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₇.trans hb),
    (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := j) _).trans (h₈.trans hb)⟩

end Entangled.ContinuousGrid.Column
