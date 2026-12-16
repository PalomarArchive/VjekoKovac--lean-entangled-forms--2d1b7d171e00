module

public import Entangled.GreenOps

/-!
# Two directional derivatives with two extra powers of spatial decay

The Schwartz seminorm bound at spatial orders zero and |V|+3 controls
the original kernel and all its directional derivatives through order two
in coordinate directions. The additional factor (1 + ‖v‖)² is absorbed
before applying the common integrable envelope.
-/

@[expose] public noncomputable section
namespace Entangled.Green

open SchwartzMap LineDeriv
open scoped ENNReal LineDeriv

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem direction_bound (k : 𝓢(V → ℝ, ℂ)) {n : ℕ} (d : Fin n → V)
    (a : ℕ) (v : V → ℝ) :
    ‖v‖^a * ‖(∂^{fun l => dir (d l)} k) v‖ ≤ SchwartzMap.seminorm ℝ a n k := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (k.le_seminorm ℝ a n v)
  simpa only [dir, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
    using (iteratedFDeriv ℝ n k v).le_opNorm (fun l => dir (d l))

private theorem decay_one (k : 𝓢(V → ℝ, ℂ)) {n : ℕ} (d : Fin n → V) (hn : n ≤ 2)
    {B : ℝ} (hb : 0 ≤ B)
    (hk : ∀ a ≤ Fintype.card V + 3, ∀ b ≤ Fintype.card V + 3,
      SchwartzMap.seminorm ℝ a b k ≤ B) (v : V → ℝ) :
    ‖(∂^{fun l => dir (d l)} k) v‖ₑ * ENNReal.ofReal (1 + ‖v‖) ^ 2 ≤
      ENNReal.ofReal (4 * B) * envelope v := by
  let N := Fintype.card V + 1
  let c := ‖(∂^{fun l => dir (d l)} k) v‖
  have hc : 0 ≤ c := norm_nonneg _
  have hl : c ≤ B := by
    simpa only [pow_zero, one_mul] using
      (direction_bound k d 0 v).trans (hk _ (by omega) _ (by omega))
  have hh : ‖v‖^(N+2) * c ≤ B :=
    (direction_bound k d (N+2) v).trans (hk _ le_rfl _ (by omega))
  have h : c * (1 + ‖v‖)^(N+2) ≤ B * (2 : ℝ)^(N+2) := by
    rcases le_total ‖v‖ 1 with hv | hv
    · exact mul_le_mul hl (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) hb
    calc
      _ ≤ c * (2 * ‖v‖)^(N+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hc
      _ = (‖v‖^(N+2) * c) * (2 : ℝ)^(N+2) := by rw [mul_pow]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hc,
    envelope, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_assoc, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  change c * (1 + ‖v‖)^2 * (1 + ‖v‖)^N ≤ 4 * B * 2^N
  rw [pow_add (1 + ‖v‖) N 2, pow_add (2 : ℝ) N 2] at h
  linarith only [h]

/-- Joint decay of the kernel and the three derivatives needed for the
two-coordinate Green identity. No factor depends on the selected pair. -/
theorem decay (k : 𝓢(V → ℝ, ℂ)) (i j : V) {B : ℝ} (hb : 0 ≤ B)
    (hk : ∀ a ≤ Fintype.card V + 3, ∀ b ≤ Fintype.card V + 3,
      SchwartzMap.seminorm ℝ a b k ≤ B) (v : V → ℝ) :
    (‖k v‖ₑ + ‖(∂_{dir i} k) v‖ₑ + ‖(∂_{dir j} k) v‖ₑ + ‖(∂_{dir j} (∂_{dir i} k)) v‖ₑ) *
      ENNReal.ofReal (1 + ‖v‖) ^ 2 ≤ ENNReal.ofReal (16 * B) * envelope v := by
  have h₀ := decay_one k (n := 0) (fun _ => i) (by decide) hb hk v
  have h₁ := decay_one k (n := 1) (fun _ => i) (by decide) hb hk v
  have h₂ := decay_one k (n := 1) (fun _ => j) (by decide) hb hk v
  have h₃ := decay_one k (n := 2) (fun l => if l = 0 then j else i) le_rfl hb hk v
  simp only [add_mul]
  refine (add_le_add (add_le_add (add_le_add h₀ h₁) h₂) h₃).trans_eq ?_
  rw [← add_mul, ← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2
  ring

end Entangled.Green
