module

public import Entangled.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The small singular values of a selected triangle

Section 3.3, equations (3.4) and (3.5) of V. Kovač,
*Entangled singular integral forms associated with undirected graphs*.

The local estimate works in real singular coordinates after the reduction
to real inputs. Outside parameters are held fixed. The two endpoint families
are expressed in orthonormal columns of the two left singular systems.
The energies on the right are the retained terms of (3.3).

The last theorem handles the three edge changes and their summation for a
general outer measure, assuming the integrated bounds on the changes.
-/

open Finset MeasureTheory
open scoped ENNReal

@[expose] public noncomputable section
namespace Entangled.Triangle

section Coordinates

variable {B I J L : Type*} [Fintype B] [Fintype I] [Fintype J] [Fintype L]

/-- At fixed outside variables these are the two kinds of factors in (3.5).
The coefficients P i j already include the retained singular value of A. -/
def endpoint (X : B → J → ℝ) (P : I → J → ℝ) (i : I) (b : B) : ℝ :=
  ∑ j, P i j * X b j

omit [Fintype I] in
/-- Parseval for a sum of the retained orthonormal columns. -/
theorem endpoint_sq [DecidableEq J] (X : B → J → ℝ) (P : I → J → ℝ)
    (hX : ∀ j k, ∑ b, X b j * X b k = if j = k then 1 else 0) (i : I) :
    ∑ b, endpoint X P i b ^ 2 = ∑ j, P i j ^ 2 := by
  have hc (j : J) : ∑ b, endpoint X P i b * X b j = P i j := by
    simp only [endpoint, Finset.sum_mul, mul_assoc]
    rw [sum_comm]
    simp only [← Finset.mul_sum, hX]
    simp
  calc
    _ = ∑ b, ∑ j, P i j * (endpoint X P i b * X b j) := by
      apply sum_congr rfl
      intro b _
      rw [sq]
      conv_lhs => rhs; unfold endpoint
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, hc, sq]

/-- The part of the denominator sum (3.3) indexed by the retained modes.
The coupling of the two full edges has entry s i * P i j. -/
def energy (K δ : ℝ) (s : I → ℝ) (a : J → ℝ) (P : I → J → ℝ) : ℝ :=
  ∑ i, ∑ j, (s i * P i j) ^ 2 / (K * δ + s i ^ 2 + a j ^ 2)

/-- The factor 12 in the control of a squared endpoint norm. -/
theorem endpoint_bound [DecidableEq J] {K δ ℓ : ℝ} (hd : 0 < K * δ)
    (hd' : K * δ ≤ ℓ ^ 2) (s : I → ℝ) (a : J → ℝ)
    (hs : ∀ i, ℓ / 2 < s i ∧ s i ≤ ℓ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ ℓ)
    (X : B → J → ℝ) (P : I → J → ℝ)
    (hX : ∀ j k, ∑ b, X b j * X b k = if j = k then 1 else 0) :
    (∑ i, ∑ b, endpoint X P i b ^ 2) ≤ 12 * energy K δ s a P := by
  unfold energy
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [endpoint_sq X P hX, Finset.mul_sum]
  apply sum_le_sum
  intro j _
  obtain ⟨h₁, h₂⟩ := shortBand hd' (ha j).1 (ha j).2 (hs i).1 (hs i).2
  have hp : 0 < K * δ + s i ^ 2 + a j ^ 2 :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd (sq_nonneg _)) (sq_nonneg _)
  rw [← mul_div_assoc, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) (sq_nonneg _)).trans_eq (by ring)

/-- Contribution when edge C changes and the other two edges are truncated.
The coordinate b uses normalized cells. D is the remaining multiplier. -/
def band (s : I → ℝ) (X : B → J → ℝ) (Y : B → L → ℝ)
    (P : I → J → ℝ) (Q : I → L → ℝ) (D : B → ℝ) : ℝ :=
  ∑ i, ∑ b, s i * D b * endpoint X P i b * endpoint Y Q i b

/-- The local band bound, using twice the product bounded by a sum of squares.
The scalar M accommodates a fixed bound on the remaining multiplier. -/
theorem band_bound [DecidableEq J] [DecidableEq L] {K δ ℓ M : ℝ}
    (hd : 0 < K * δ) (hd' : K * δ ≤ ℓ ^ 2) (hl : 0 < ℓ) (hm : 0 ≤ M)
    (s : I → ℝ) (a : J → ℝ) (c : L → ℝ)
    (hs : ∀ i, ℓ / 2 < s i ∧ s i ≤ ℓ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ ℓ)
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ ℓ)
    (X : B → J → ℝ) (Y : B → L → ℝ) (P : I → J → ℝ) (Q : I → L → ℝ)
    (D : B → ℝ) (hD : ∀ b, |D b| ≤ M)
    (hX : ∀ j k, ∑ b, X b j * X b k = if j = k then 1 else 0)
    (hY : ∀ j k, ∑ b, Y b j * Y b k = if j = k then 1 else 0) :
    |band s X Y P Q D| ≤ 6 * ℓ * M * (energy K δ s a P + energy K δ s c Q) := by
  have h₁ := endpoint_bound hd hd' s a hs ha X P hX
  have h₂ := endpoint_bound hd hd' s c hs hc Y Q hY
  calc
    _ ≤ ℓ * M / 2 * ((∑ i, ∑ b, endpoint X P i b ^ 2) +
                     (∑ i, ∑ b, endpoint Y Q i b ^ 2)) := by
      unfold band
      rw [← sum_add_distrib, Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i _
      rw [← sum_add_distrib, Finset.mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      let p := endpoint X P i b
      let q := endpoint Y Q i b
      have hsi : 0 ≤ s i := le_trans (by positivity) (hs i).1.le
      have h0 : |s i * D b| ≤ ℓ * M := by
        rw [abs_mul, abs_of_nonneg hsi]
        exact mul_le_mul (hs i).2 (hD b) (abs_nonneg _) hl.le
      have h3 : |p * q| ≤ (p ^ 2 + q ^ 2) / 2 := by
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (p + q)], by nlinarith [sq_nonneg (p - q)]⟩
      rw [mul_assoc (s i * D b), abs_mul]
      exact (mul_le_mul h0 h3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ ℓ * M / 2 * (12 * energy K δ s a P + 12 * energy K δ s c Q) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = _ := by ring

end Coordinates

section SingularExpansion

variable {A B C I J L : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype J] [Fintype L]

/-- Matrix kernels in normalized cell coordinates from retained modes. -/
def synth (s : I → ℝ) (U : A → I → ℝ) (V : C → I → ℝ) (x : A) (y : C) : ℝ :=
  ∑ i, s i * U x i * V y i

/-- Coefficients of an endpoint after integrating out the common vertex. -/
def coupling (a : J → ℝ) (U : A → I → ℝ) (V : A → J → ℝ) (D : A → ℝ) (i : I) (j : J) : ℝ :=
  ∑ x, a j * U x i * D x * V x j

/-- The triangle form in the orthonormal basis of normalized cell indicators.
Each vertex occurs in two kernels, so the two square roots of its cell mass
give exactly the integration weight. -/
def contraction (F : B → A → ℝ) (G : B → C → ℝ) (W : A → C → ℝ)
    (DA : A → ℝ) (DB : B → ℝ) (DC : C → ℝ) : ℝ :=
  ∑ b, ∑ x, ∑ y, W x y * DA x * DB b * DC y * F b x * G b y

omit [Fintype I] [Fintype B] in
theorem endpoint_coupling (a : J → ℝ) (U : A → I → ℝ) (X : B → J → ℝ)
    (V : A → J → ℝ) (D : A → ℝ) (i : I) (b : B) :
    endpoint X (coupling a U V D) i b =
      ∑ x, U x i * D x * synth a X V b x := by
  simp only [endpoint, coupling, synth, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro j _
  ring

/-- Identity (3.5) inserted into the triangle contraction. -/
theorem contraction_eq_band (s : I → ℝ) (a : J → ℝ) (c : L → ℝ)
    (U : A → I → ℝ) (V : C → I → ℝ) (X : B → J → ℝ) (Y : B → L → ℝ)
    (R : A → J → ℝ) (T : C → L → ℝ) (DA : A → ℝ) (DB : B → ℝ) (DC : C → ℝ) :
    contraction (synth a X R) (synth c Y T) (synth s U V) DA DB DC =
      band s X Y (coupling a U R DA) (coupling c V T DC) DB := by
  unfold contraction band
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [endpoint_coupling]
  calc
    _ = ∑ x, ∑ y, ∑ i, s i * DB b * (U x i * DA x * synth a X R b x) *
        (V y i * DC y * synth c Y T b y) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [show synth s U V x y = ∑ i, s i * U x i * V y i from rfl]
      simp only [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ x, ∑ i, ∑ y, s i * DB b * (U x i * DA x * synth a X R b x) *
        (V y i * DC y * synth c Y T b y) := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [Finset.mul_sum _ _ (s i * DB b), Finset.sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]

/-- Local triangle estimate for the actual three kernels assembled from the
retained singular modes. No bound on the number of modes occurs. -/
theorem contraction_bound [DecidableEq J] [DecidableEq L] {K δ ℓ M : ℝ}
    (hd : 0 < K * δ) (hd' : K * δ ≤ ℓ ^ 2) (hl : 0 < ℓ) (hm : 0 ≤ M)
    (s : I → ℝ) (a : J → ℝ) (c : L → ℝ)
    (hs : ∀ i, ℓ / 2 < s i ∧ s i ≤ ℓ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ ℓ)
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ ℓ)
    (U : A → I → ℝ) (V : C → I → ℝ) (X : B → J → ℝ) (Y : B → L → ℝ)
    (R : A → J → ℝ) (T : C → L → ℝ) (DA : A → ℝ) (DB : B → ℝ) (DC : C → ℝ)
    (hD : ∀ b, |DB b| ≤ M)
    (hX : ∀ j k, ∑ b, X b j * X b k = if j = k then 1 else 0)
    (hY : ∀ j k, ∑ b, Y b j * Y b k = if j = k then 1 else 0) :
    |contraction (synth a X R) (synth c Y T) (synth s U V) DA DB DC| ≤
      6 * ℓ * M * (energy K δ s a (coupling a U R DA) +
        energy K δ s c (coupling c V T DC)) := by
  rw [contraction_eq_band]
  exact band_bound hd hd' hl hm s a c hs ha hc X Y _ _ DB hD hX hY

end SingularExpansion

section Weighted

variable {H G A B C I J L : Type*}
  [Fintype H] [Fintype G] [Fintype A] [Fintype B] [Fintype C]
  [Fintype I] [Fintype J] [Fintype L]

/-- Hypotheses on the retained entries from (3.2), in the coordinates of (3.3).
The two Bessel bounds are uniform over one outside group each. The total
budget includes the outside marginals of the two main terms and the ordinary
product-measure integral of the error. -/
def Split (δ M : ℝ) (μ : H → ℝ) (ν : G → ℝ) (s : I → ℝ) (a : J → ℝ)
    (P : H → G → I → J → ℝ) (budget : ℝ) : Prop :=
  ∃ (p q e : H → G → I → J → ℝ) (T : G → ℝ) (R : H → ℝ),
    (∀ h k i j, s i * P h k i j = s i * p h k i j + a j * q h k i j +
      Real.sqrt δ * e h k i j) ∧
    (∀ k, 0 ≤ T k) ∧ (∀ h, 0 ≤ R h) ∧
    (∀ h k, ∑ i, ∑ j, p h k i j ^ 2 ≤ T k) ∧
    (∀ h k, ∑ i, ∑ j, q h k i j ^ 2 ≤ R h) ∧
    M * (∑ k, ν k * T k) + M * (∑ h, μ h * R h) +
      (∑ h, μ h * ∑ k, ν k * ∑ i, ∑ j, e h k i j ^ 2) ≤ budget

/-- Apply the weighted block bound (3.3) to exactly the retained entries. -/
theorem weighted_energy {δ K M budget : ℝ} (hd : 0 < δ) (hK : 0 < K)
    (μ : H → ℝ) (ν : G → ℝ) (w : H → G → ℝ)
    (hμ : ∀ h, 0 ≤ μ h) (hν : ∀ k, 0 ≤ ν k) (hw : ∀ h k, 0 ≤ w h k)
    (hu : ∀ h k, w h k ≤ K) (hw₁ : ∀ k, ∑ h, μ h * w h k ≤ M)
    (hw₂ : ∀ h, ∑ k, ν k * w h k ≤ M)
    (s : I → ℝ) (a : J → ℝ) (P : H → G → I → J → ℝ)
    (h : Split δ M μ ν s a P budget) :
    (∑ h, μ h * ∑ k, ν k * (w h k * energy K δ s a (P h k))) ≤ 3 * budget := by
  obtain ⟨p,q,e,T,R,he,ht,hr,hp,hq,hb⟩ := h
  have H := Spectral.weighted_block hd hK μ ν w hμ hν hw hu hw₁ hw₂ s a
    (fun h k i j => s i * P h k i j) p q e he T R ht hr
    (by simpa only [Real.norm_eq_abs, sq_abs] using hp)
    (by simpa only [Real.norm_eq_abs, sq_abs] using hq)
  simp only [Real.norm_eq_abs, sq_abs] at H
  apply le_trans _ (H.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)))
  simp only [energy, Finset.mul_sum, mul_div_assoc, le_refl]

/-- Local triangle contraction integrated over both outside groups. The
constant is independent of the number of cells and retained singular values.
This uses (3.3) twice with the two sets of factor witnesses supplied by Split. -/
theorem weighted_contraction [DecidableEq J] [DecidableEq L]
    {δ K M ℓ D Ea Ec : ℝ} (hd : 0 < δ) (hK : 0 < K)
    (hd' : K * δ ≤ ℓ ^ 2) (hl : 0 < ℓ) (hD : 0 ≤ D)
    (μ : H → ℝ) (ν : G → ℝ) (w : H → G → ℝ)
    (hμ : ∀ h, 0 ≤ μ h) (hν : ∀ k, 0 ≤ ν k) (hw : ∀ h k, 0 ≤ w h k)
    (hu : ∀ h k, w h k ≤ K) (hw₁ : ∀ k, ∑ h, μ h * w h k ≤ M)
    (hw₂ : ∀ h, ∑ k, ν k * w h k ≤ M)
    (s : I → ℝ) (a : J → ℝ) (c : L → ℝ)
    (hs : ∀ i, ℓ / 2 < s i ∧ s i ≤ ℓ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ ℓ)
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ ℓ)
    (U : A → I → ℝ) (V : C → I → ℝ) (X : B → J → ℝ) (Y : B → L → ℝ)
    (R : A → J → ℝ) (T : C → L → ℝ)
    (DA : H → G → A → ℝ) (DB : H → G → B → ℝ) (DC : H → G → C → ℝ)
    (hb : ∀ h k b, |DB h k b| ≤ D)
    (hX : ∀ j k, ∑ b, X b j * X b k = if j = k then 1 else 0)
    (hY : ∀ j k, ∑ b, Y b j * Y b k = if j = k then 1 else 0)
    (hp : Split δ M μ ν s a (fun h k => coupling a U R (DA h k)) Ea)
    (hq : Split δ M μ ν s c (fun h k => coupling c V T (DC h k)) Ec) :
    (∑ h, μ h * ∑ k, ν k * (w h k * |contraction (synth a X R) (synth c Y T)
      (synth s U V) (DA h k) (DB h k) (DC h k)|)) ≤ 18 * ℓ * D * (Ea + Ec) := by
  have h₁ := weighted_energy hd hK μ ν w hμ hν hw hu hw₁ hw₂ s a _ hp
  have h₂ := weighted_energy hd hK μ ν w hμ hν hw hu hw₁ hw₂ s c _ hq
  have he : 18 * ℓ * D * (Ea + Ec) = 6 * ℓ * D * (3 * Ea + 3 * Ec) := by ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  rw [← sum_add_distrib, Finset.mul_sum]
  apply sum_le_sum
  intro h _
  rw [← mul_add, mul_left_comm, ← sum_add_distrib, Finset.mul_sum _ _ (6 * ℓ * D)]
  apply mul_le_mul_of_nonneg_left _ (hμ h)
  apply sum_le_sum
  intro k _
  rw [← mul_add, mul_left_comm (6 * ℓ * D), ← mul_add, mul_left_comm (6 * ℓ * D)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (contraction_bound (mul_pos hK hd) hd' hl hD s a c hs ha hc U V X Y R T
      (DA h k) (DB h k) (DC h k) (hb h k) hX hY) (hw h k)) (hν k)

end Weighted

section Summation

variable {E : Type*} [NormedAddCommGroup E]

/-- Changing only one cutoff at a time from level n to level n + 1. -/
def changes (F : ℕ → ℕ → ℕ → E) (n : ℕ) : ℝ≥0∞ :=
  ‖F n n n - F (n + 1) n n‖ₑ +
    ‖F (n + 1) n n - F (n + 1) (n + 1) n‖ₑ +
    ‖F (n + 1) (n + 1) n - F (n + 1) (n + 1) (n + 1)‖ₑ

/-- It suffices to reach zero at any finite depth. For a finite spectrum
this depth may depend on all outside parameters. -/
theorem telescope (F : ℕ → ℕ → ℕ → E) (hz : ∃ n, F n n n = 0) :
    ‖F 0 0 0‖ₑ ≤ ∑' n : ℕ, changes F n := by
  obtain ⟨N, hN⟩ := hz
  let f (n : ℕ) := F n n n
  have h : ∑ n ∈ range N, (f n - f (n + 1)) = F 0 0 0 := by
    rw [sum_range_sub', show f N = 0 from hN, sub_zero]
  apply le_trans _ (ENNReal.sum_le_tsum (f := changes F) (range N))
  rw [← h]
  apply (enorm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  let a := F (n + 1) n n
  let b := F (n + 1) (n + 1) n
  have he : f n - f (n + 1) = ((f n - a) + (a - b)) + (b - f (n + 1)) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [he]
  exact (enorm_add_le _ _).trans (add_le_add_left (enorm_add_le _ _) _)

/-- The geometric majorant left after pulling out the common loss H^d. -/
def geom (d n : ℕ) : ℝ := ((n : ℝ) + 1) ^ d * (1 / 2 : ℝ) ^ n

theorem geom_summable (d : ℕ) : Summable (geom d) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one d
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have ht := ((summable_nat_add_iff 1).mpr h).mul_left (2 : ℝ)
  refine ht.congr ?_
  intro n
  unfold geom
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  ring

/-- Scale summation in (3.4) for measurable integrated changes. The coefficient C
absorbs the three edge choices and the two vertex bounds. H may include the
initial logarithm. No common cutoff in the outer variable is assumed. -/
theorem short_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → ℕ → ℕ → ℕ → E) (hz : ∀ x, ∃ n, F x n n n = 0)
    (hmeas : ∀ n, AEMeasurable (fun x => changes (F x) n) μ)
    {C ℓ H : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hH : 1 ≤ H) (d : ℕ)
    (hc : ∀ n : ℕ, (∫⁻ x, changes (F x) n ∂μ) ≤
      ENNReal.ofReal (C * ℓ * (1 / 2 : ℝ) ^ n * (H + n) ^ d)) :
    (∫⁻ x, ‖F x 0 0 0‖ₑ ∂μ) ≤ ENNReal.ofReal
      (C * ℓ * H ^ d * ∑' n, geom d n) := by
  have hHp : 0 < H := by linarith
  apply (lintegral_mono (μ := μ) fun x => telescope (F x) (hz x)).trans
  rw [lintegral_tsum hmeas, ← (geom_summable d).tsum_mul_left (C * ℓ * H ^ d)]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold geom; positivity)
    ((geom_summable d).mul_left (C * ℓ * H ^ d))]
  apply ENNReal.tsum_le_tsum
  intro n
  apply (hc n).trans
  apply ENNReal.ofReal_le_ofReal
  have h : H + n ≤ H * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) n)]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d)
    (show 0 ≤ C * ℓ * (1 / 2 : ℝ) ^ n by positivity)).trans_eq
  rw [mul_pow, geom]
  ring

end Summation
end Entangled.Triangle
