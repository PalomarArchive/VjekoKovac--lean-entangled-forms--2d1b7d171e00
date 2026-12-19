module

public import Entangled.GraphMajorant
public import Entangled.LargeBound

/-!
# Small singular values with measurable upper bounds

This adapts `Modes.short_modes` and `Modes.incident_bound`. The
telescoping terms are charged directly to the measurable arm tests
of §6.2. The projected terms need no measurability assumptions.
-/

open Matrix Finset Filter MeasureTheory Entangled.ContinuousGrid
open scoped ENNReal Topology
@[expose] public noncomputable section

namespace Entangled.Modes

variable {A B C H G : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype H] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq H] [DecidableEq G]
  {K M : ℝ}

theorem short_majorized {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω)
    (d : Ω → TriangleData A B C H G K M) {l R P : ℝ} (hl : 0 < l)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hP : 1 ≤ P) (k : ℕ)
    (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, K * δ n ≤ (l * (1/2)^n / 2)^2)
    (hs : ∀ n : ℕ, Majorant m (fun x => (d x).stars (δ n)) (R * (P + n)^k)) :
    (∫⁻ x, ‖(d x).trunc l‖ₑ ∂m) ≤ ENNReal.ofReal
      (32 * M * l * R * P^k * ∑' n, Triangle.geom k n) := by
  choose F hf using fun n => (hs n).ennreal
  let L (n : ℕ) := l * (1/2)^n
  have hL (n : ℕ) : 0 < L n := by unfold L; positivity
  let W (n : ℕ) (x : Ω) :=
    ENNReal.ofReal (32 * M * L n) * F n x
  have hm (n : ℕ) : AEMeasurable (W n) m := aemeasurable_const.mul (hf n).1
  have he (x : Ω) : ‖(d x).trunc l‖ₑ ≤ ∑' n, W n x := by
    obtain ⟨N,hN⟩ := (d x).terminal l
    let f (n : ℕ) := (d x).trunc (L n)
    have h : ∑ n ∈ range N, (f n - f (n + 1)) = (d x).trunc l := by
      rw [sum_range_sub', show f N = 0 from hN, sub_zero]
      simp only [f,L,pow_zero,mul_one]
    rw [← h]
    apply (enorm_sum_le _ _).trans
    apply le_trans _ (ENNReal.sum_le_tsum (f := fun n => W n x) (range N))
    apply sum_le_sum
    intro n _
    have hl' : L (n + 1) = L n / 2 := by unfold L; rw [pow_succ]; ring
    change ‖(d x).trunc (L n) - (d x).trunc (L (n + 1))‖ₑ ≤ _
    unfold W
    refine le_trans ?_ (mul_le_mul_right ((hf n).2.2 x) _)
    rw [hl', Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by have := hL n; positivity)]
    exact ENNReal.ofReal_le_ofReal ((d x).step (hd n) (hL n) (hδ n))
  apply (lintegral_mono (μ := m) he).trans
  rw [lintegral_tsum hm, ← (Triangle.geom_summable k).tsum_mul_left (32 * M * l * R * P^k)]
  have hp := zero_lt_one.trans_le hP
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold Triangle.geom; positivity)
    ((Triangle.geom_summable k).mul_left (32 * M * l * R * P^k))]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold W
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (hf n).2.1 _).trans
  rw [← ENNReal.ofReal_mul (by have := hL n; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hn : P + n ≤ P * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) n)]
  unfold L
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hn k) hR) (by positivity)).trans_eq
  rw [mul_pow, Triangle.geom]
  ring

variable {t : ℝ}

theorem incident_majorized {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω)
    (d : Ω → TriangleData A B C H G K M) (b : ∀ x, Incidence (d x) t)
    {δ₀ R B₀ B₁ P : ℝ} (hd₀ : 0 < δ₀) (hK : 1 ≤ K) (hM : 0 ≤ M) (ht : 0 < t)
    (hkδ : K * δ₀ ≤ t ^ 2) (hR : K * t ≤ R) (hB : 0 ≤ B₁) (hP : 1 ≤ P)
    (h₀ : Majorant m (fun x => (b x).budget δ₀) B₀)
    (k : ℕ) (δ : ℕ → ℝ) (hd : ∀ n, 0 < δ n)
    (hδ : ∀ n : ℕ, K * δ n ≤ (t * (1/2)^n / 2)^2)
    (hs : ∀ n, Majorant m (fun x => (d x).stars (δ n)) (B₁ * (P + n)^k)) :
    (∫⁻ x, ‖(b x).charge‖ₑ ∂m) ≤ ENNReal.ofReal B₀ +
      ENNReal.ofReal (32 * M * R * B₁ * P^k * ∑' n, Triangle.geom k n) := by
  obtain ⟨F, hF, hf, he⟩ := h₀.ennreal
  have hk := zero_le_one.trans hK
  have hpt (x : Ω) : ‖(b x).charge‖ₑ ≤ F x +
      ENNReal.ofReal K * ‖(d x).trunc t‖ₑ := by
    refine le_trans ?_ (add_le_add (he x) le_rfl)
    have hu := (b x).pointwise hd₀ hK ht hkδ
    have he := abs_add_le ((b x).charge - K * (d x).trunc t) (K * (d x).trunc t)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg hk] at he
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hk]
    apply le_trans _ ENNReal.ofReal_add_le
    have hnn := abs_nonneg ((b x).charge - K * (d x).trunc t)
    exact ENNReal.ofReal_le_ofReal (by linarith only [hu, he, hnn])
  apply (lintegral_mono (μ := m) hpt).trans
  rw [lintegral_add_left' hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply add_le_add hf
  apply (mul_le_mul_right (short_majorized m d ht hM hB hP k δ hd hδ hs) _).trans
  rw [← ENNReal.ofReal_mul hk]
  apply ENNReal.ofReal_le_ofReal
  have hg : 0 ≤ ∑' n, Triangle.geom k n := tsum_nonneg fun n => by unfold Triangle.geom; positivity
  have hp := zero_le_one.trans hP
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 32 * M)) hB)
      (pow_nonneg hp k)) hg)
  exact le_of_eq (by ring)

end Entangled.Modes
