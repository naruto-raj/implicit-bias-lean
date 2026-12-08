/-
# M3a proofs, part 6: the loss along gradient descent tends to zero (M3a.2)

Write `R_t` for the loss at the `t`-th iterate, `G_t` for the gradient there, and `γ` for
the margin of the max-margin direction. For `0 < η ≤ 1` and `‖z i‖ ≤ 1`:

* one step: if `R w ≤ 1` then `R (w - η G w) ≤ R w - (η/4) ‖G w‖²`;
* hence `R_t ≤ 1` for all `t`, and `R_{t+1} ≤ R_t - c R_t²` with `c = η γ² / 4`;
* hence `(1 + c t) R_t ≤ 1` for all `t` (induction), so `R_t → 0`.

This proves the statement M3a.2 of `ImplicitBias/Spec/M3a.lean`.
-/
import ImplicitBias.M3a.Loss

open Filter Topology

namespace ImplicitBias

/-- The induction step of the `1/t` rate, as a fact about real numbers:
`1 - (a + c)(R - c R²) = (1 - a R)(1 - c R) + (c R)²`. -/
theorem rate_step {a c R R' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hcR : c * R ≤ 1)
    (h : a * R ≤ 1) (h' : R' ≤ R - c * R ^ 2) : (a + c) * R' ≤ 1 := by
  have h1 : (a + c) * R' ≤ (a + c) * (R - c * R ^ 2) :=
    mul_le_mul_of_nonneg_left h' (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hcR), sq_nonneg (c * R)]

/-- The rate constant `η γ² / 4` is at most one. -/
theorem rate_const_le_one {η γ : ℝ} (hη1 : η ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    η * γ ^ 2 / 4 ≤ 1 := by
  have h1 : γ ^ 2 ≤ 1 := by nlinarith
  have h2 := mul_nonneg (sub_nonneg.mpr hη1) (sq_nonneg γ)
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem gdExp_zero (z : Fin n → V) (η : ℝ) : gdExp z η 0 = 0 := rfl

theorem gdExp_succ (z : Fin n → V) (η : ℝ) (t : ℕ) :
    gdExp z η (t + 1) = gdExp z η t - η • gradExpLoss z (gdExp z η t) := rfl

/-- The margin of a max-margin direction is at most one when `‖z i‖ ≤ 1`. -/
theorem margin_le_one [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) : margin z u₀ ≤ 1 := by
  have h1 := margin_mul_expLoss_le_norm z hu₀ 0
  have h2 := norm_gradExpLoss_le z hz 0
  rw [expLoss_zero, mul_one] at h1
  rw [expLoss_zero] at h2
  linarith

/-- **One step of gradient descent.** If `R w ≤ 1` then
`R (w - η G w) ≤ R w - (η/4) ‖G w‖²`. -/
theorem expLoss_step_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (w : V) (hR : expLoss z w ≤ 1) :
    expLoss z (w - η • gradExpLoss z w)
      ≤ expLoss z w - η / 4 * ‖gradExpLoss z w‖ ^ 2 := by
  have hG := norm_gradExpLoss_le z hz w
  have hG0 := norm_nonneg (gradExpLoss z w)
  have hR0 : 0 ≤ expLoss z w := le_trans hG0 hG
  have e2 : ‖-(η • gradExpLoss z w)‖ = η * ‖gradExpLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hv : ‖-(η • gradExpLoss z w)‖ ≤ 1 := by
    rw [e2]
    nlinarith [mul_nonneg hG0 (sub_nonneg.mpr hη1)]
  have e1 : inner ℝ (gradExpLoss z w) (-(η • gradExpLoss z w))
      = -(η * ‖gradExpLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := expLoss_add_le z hz w (-(η • gradExpLoss z w)) hv
  rw [← sub_eq_add_neg w (η • gradExpLoss z w), e1, e2] at h
  have hηR : η * expLoss z w ≤ 1 := by
    nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hη1)]
  have hp : 0 ≤ η * ‖gradExpLoss z w‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hηR)]

/-- The loss never exceeds its starting value `1` along gradient descent. -/
theorem expLoss_gdExp_le_one [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (t : ℕ) : expLoss z (gdExp z η t) ≤ 1 := by
  induction t with
  | zero => exact le_of_eq (by rw [gdExp_zero, expLoss_zero])
  | succ t ih =>
    have h := expLoss_step_le z hz hη hη1 (gdExp z η t) ih
    rw [← gdExp_succ] at h
    have hp : 0 ≤ η / 4 * ‖gradExpLoss z (gdExp z η t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - (η γ² / 4) R_t²`. -/
theorem expLoss_gdExp_succ_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (t : ℕ) :
    expLoss z (gdExp z η (t + 1))
      ≤ expLoss z (gdExp z η t) - η * margin z u₀ ^ 2 / 4 * expLoss z (gdExp z η t) ^ 2 := by
  have h := expLoss_step_le z hz hη hη1 (gdExp z η t) (expLoss_gdExp_le_one z hz hη hη1 t)
  rw [← gdExp_succ] at h
  have hB := margin_mul_expLoss_le_norm z hu₀ (gdExp z η t)
  have hR0 := (expLoss_pos z (gdExp z η t)).le
  have hsq : (margin z u₀ * expLoss z (gdExp z η t)) ^ 2
      ≤ ‖gradExpLoss z (gdExp z η t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le hR0) hB 2
  have hη4 : 0 ≤ η / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hη4]

/-- **The `1/t` rate.** `(1 + c t) R_t ≤ 1` with `c = η γ² / 4`. -/
theorem one_add_mul_expLoss_gdExp_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (t : ℕ) :
    (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) * expLoss z (gdExp z η t) ≤ 1 := by
  have hc0 : 0 ≤ η * margin z u₀ ^ 2 / 4 :=
    div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (by norm_num)
  have hc1 := rate_const_le_one hη1 hγ (margin_le_one z hz hu₀)
  induction t with
  | zero => simp [gdExp_zero, expLoss_zero]
  | succ t ih =>
    have hR1 := expLoss_gdExp_le_one z hz hη hη1 t
    have hR0 := (expLoss_pos z (gdExp z η t)).le
    have hcR : η * margin z u₀ ^ 2 / 4 * expLoss z (gdExp z η t) ≤ 1 := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hR1)]
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ha : 0 ≤ 1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ) := by
      have := mul_nonneg hc0 ht
      linarith
    have h := rate_step ha hc0 hcR ih (expLoss_gdExp_succ_le z hz hu₀ hγ hη hη1 t)
    have hcast : (1 + η * margin z u₀ ^ 2 / 4 * ((t + 1 : ℕ) : ℝ))
        = 1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ) + η * margin z u₀ ^ 2 / 4 := by
      push_cast
      ring
    rw [hcast]
    exact h

/-- **The loss tends to zero along gradient descent.** -/
theorem tendsto_expLoss_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun t => expLoss z (gdExp z η t)) atTop (𝓝 0) := by
  have hc0 : 0 < η * margin z u₀ ^ 2 / 4 :=
    div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num)
  have hc1 := rate_const_le_one hη1 hγ (margin_le_one z hz hu₀)
  have hlim : Tendsto (fun t : ℕ => (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (η * margin z u₀ ^ 2 / 4)⁻¹
    rwa [mul_zero] at h
  have hbound : ∀ t : ℕ, expLoss z (gdExp z η t)
      ≤ (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1)) := by
    intro t
    have hrate := one_add_mul_expLoss_gdExp_le z hz hu₀ hγ hη hη1 t
    have hR0 := (expLoss_pos z (gdExp z η t)).le
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hpos : 0 < η * margin z u₀ ^ 2 / 4 * ((t : ℝ) + 1) := mul_pos hc0 ht
    have hle : η * margin z u₀ ^ 2 / 4 * ((t : ℝ) + 1) * expLoss z (gdExp z η t) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hR0]
    have hfac : 0 ≤ (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1)) :=
      mul_nonneg (inv_nonneg.mpr hc0.le) (div_nonneg zero_le_one ht.le)
    calc expLoss z (gdExp z η t)
        = (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1))
            * (η * margin z u₀ ^ 2 / 4 * ((t : ℝ) + 1) * expLoss z (gdExp z η t)) := by
          rw [one_div, ← mul_inv, inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hle hfac
      _ = (η * margin z u₀ ^ 2 / 4)⁻¹ * (1 / ((t : ℝ) + 1)) := mul_one _
  exact squeeze_zero (fun t => (expLoss_pos z (gdExp z η t)).le) hbound hlim

/-- **M3a.2 is proved.** -/
theorem m3a_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3a_2 z :=
  fun hz hsep _ hη hη1 => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_expLoss_gdExp z hz hu₀ hγ hη hη1

end ImplicitBias
