/-
# M3b proofs, part 2: the logistic loss along gradient descent tends to zero (M3b.1)

Write `R_t` for the loss at the `t`-th iterate, `G_t` for the gradient there, `Q_t` for the
average derivative, and `γ` for the margin of the max-margin direction. For `0 < η ≤ 1` and
`‖z i‖ ≤ 1`:

* one step: `R (w - η G w) ≤ R w - (η/4) ‖G w‖²`, with no condition on `w`;
* hence `R_t ≤ R_0 ≤ 1` for all `t`, and `R_{t+1} ≤ R_t - c R_t²` with
  `c = (η γ² / 4) / (1 + n)²`, because `γ Q ≤ ‖G‖` and `R ≤ (1 + n) Q`;
* hence `(1 + c t) R_t ≤ 1` for all `t` (the induction of M3a), so `R_t → 0`.

This proves the statement M3b.1 of `ImplicitBias/Spec/M3b.lean`.
-/
import ImplicitBias.M3b.Loss
import ImplicitBias.M3a.Descent

open Filter Topology

namespace ImplicitBias

/-- The rate constant for the logistic loss: `(η γ² / 4) / (1 + n)²`. -/
noncomputable def rateB (η γ : ℝ) (n : ℕ) : ℝ := η * γ ^ 2 / 4 * ((1 + (n : ℝ))⁻¹) ^ 2

theorem inv_one_add_natCast_pos (n : ℕ) : 0 < (1 + (n : ℝ))⁻¹ := by
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact inv_pos.mpr (by linarith)

theorem inv_one_add_natCast_le_one (n : ℕ) : (1 + (n : ℝ))⁻¹ ≤ 1 := by
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hN : (0 : ℝ) < 1 + (n : ℝ) := by linarith
  have h1 : (1 + (n : ℝ))⁻¹ * 1 ≤ (1 + (n : ℝ))⁻¹ * (1 + (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hN).le
  rwa [inv_mul_cancel₀ hN.ne', mul_one] at h1

theorem rateB_pos {η γ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (n : ℕ) : 0 < rateB η γ n := by
  unfold rateB
  exact mul_pos (div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num))
    (pow_pos (inv_one_add_natCast_pos n) 2)

theorem rateB_le_one {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    rateB η γ n ≤ 1 := by
  have h0 : 0 ≤ η * γ ^ 2 / 4 := (div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num)).le
  have h1 := rate_const_le_one hη1 hγ hγ1
  have hx := (inv_one_add_natCast_pos n).le
  have hx1 := inv_one_add_natCast_le_one n
  have hx2 : ((1 + (n : ℝ))⁻¹) ^ 2 ≤ 1 := by nlinarith
  unfold rateB
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx2)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem gdLogistic_zero (z : Fin n → V) (η : ℝ) : gdLogistic z η 0 = 0 := rfl

theorem gdLogistic_succ (z : Fin n → V) (η : ℝ) (t : ℕ) :
    gdLogistic z η (t + 1) = gdLogistic z η t - η • gradLogisticLoss z (gdLogistic z η t) := rfl

/-- **One step, sharp form.**
`R (w - η G w) ≤ R w - η ‖G w‖² + ¾ (η ‖G w‖)² Q w`. -/
theorem logisticLoss_step_le' [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : V) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w + -(η * ‖gradLogisticLoss z w‖ ^ 2)
        + 3 / 4 * (η * ‖gradLogisticLoss z w‖) ^ 2 * avgSigm z w := by
  have hG := norm_gradLogisticLoss_le z hz w
  have hG0 := norm_nonneg (gradLogisticLoss z w)
  have hQ1 := avgSigm_le_one z w
  have e2 : ‖-(η • gradLogisticLoss z w)‖ = η * ‖gradLogisticLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hv : ‖-(η • gradLogisticLoss z w)‖ ≤ 1 := by
    rw [e2]
    nlinarith [mul_nonneg hG0 (sub_nonneg.mpr hη1)]
  have e1 : inner ℝ (gradLogisticLoss z w) (-(η • gradLogisticLoss z w))
      = -(η * ‖gradLogisticLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := logisticLoss_add_le z hz w (-(η • gradLogisticLoss z w)) hv
  rw [← sub_eq_add_neg w (η • gradLogisticLoss z w), e1, e2] at h
  exact h

/-- **One step.** `R (w - η G w) ≤ R w - (η/4) ‖G w‖²`. -/
theorem logisticLoss_step_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (w : V) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - η / 4 * ‖gradLogisticLoss z w‖ ^ 2 := by
  have h := logisticLoss_step_le' z hz hη hη1 w
  have hQ0 := (avgSigm_pos z w).le
  have hQ1 := avgSigm_le_one z w
  have hηQ : η * avgSigm z w ≤ 1 := by
    nlinarith [mul_nonneg hQ0 (sub_nonneg.mpr hη1)]
  have hp : 0 ≤ η * ‖gradLogisticLoss z w‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hηQ)]

/-- The loss never exceeds one along gradient descent. -/
theorem logisticLoss_gdLogistic_le_one [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (t : ℕ) : logisticLoss z (gdLogistic z η t) ≤ 1 := by
  induction t with
  | zero => exact logisticLoss_zero_le z
  | succ t ih =>
    have h := logisticLoss_step_le z hz hη hη1 (gdLogistic z η t)
    rw [← gdLogistic_succ] at h
    have hp : 0 ≤ η / 4 * ‖gradLogisticLoss z (gdLogistic z η t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - c R_t²`. -/
theorem logisticLoss_gdLogistic_succ_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (t : ℕ) :
    logisticLoss z (gdLogistic z η (t + 1))
      ≤ logisticLoss z (gdLogistic z η t)
        - rateB η (margin z u₀) n * logisticLoss z (gdLogistic z η t) ^ 2 := by
  have h := logisticLoss_step_le z hz hη hη1 (gdLogistic z η t)
  rw [← gdLogistic_succ] at h
  have hB := margin_mul_avgSigm_le_norm z hu₀ (gdLogistic z η t)
  have hR0 := (logisticLoss_pos z (gdLogistic z η t)).le
  have hQ0 := (avgSigm_pos z (gdLogistic z η t)).le
  have hRQ := logisticLoss_le_mul_avgSigm z (gdLogistic z η t)
    (logisticLoss_gdLogistic_le_one z hz hη hη1 t)
  have hx := inv_one_add_natCast_pos n
  have hq : (1 + (n : ℝ))⁻¹ * logisticLoss z (gdLogistic z η t)
      ≤ avgSigm z (gdLogistic z η t) := by
    have h1 := mul_le_mul_of_nonneg_left hRQ hx.le
    have hN : (1 + (n : ℝ)) ≠ 0 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    rwa [← mul_assoc, inv_mul_cancel₀ hN, one_mul] at h1
  have hsqQ : ((1 + (n : ℝ))⁻¹ * logisticLoss z (gdLogistic z η t)) ^ 2
      ≤ avgSigm z (gdLogistic z η t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hx.le hR0) hq 2
  have hsqG : (margin z u₀ * avgSigm z (gdLogistic z η t)) ^ 2
      ≤ ‖gradLogisticLoss z (gdLogistic z η t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le hQ0) hB 2
  have hη4 : 0 ≤ η / 4 := by linarith
  have hηγ : 0 ≤ η / 4 * margin z u₀ ^ 2 := mul_nonneg hη4 (sq_nonneg _)
  unfold rateB
  nlinarith [mul_le_mul_of_nonneg_left hsqQ hηγ, mul_le_mul_of_nonneg_left hsqG hη4]

/-- **The `1/t` rate.** `(1 + c t) R_t ≤ 1`. -/
theorem one_add_mul_logisticLoss_gdLogistic_le [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (t : ℕ) :
    (1 + rateB η (margin z u₀) n * (t : ℝ)) * logisticLoss z (gdLogistic z η t) ≤ 1 := by
  have hc0 := (rateB_pos hη hγ n).le
  have hc1 := rateB_le_one hη hη1 hγ (margin_le_one z hz hu₀) n
  induction t with
  | zero => simpa [gdLogistic_zero] using logisticLoss_zero_le z
  | succ t ih =>
    have hR1 := logisticLoss_gdLogistic_le_one z hz hη hη1 t
    have hR0 := (logisticLoss_pos z (gdLogistic z η t)).le
    have hcR : rateB η (margin z u₀) n * logisticLoss z (gdLogistic z η t) ≤ 1 := by
      nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hR1)]
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ha : 0 ≤ 1 + rateB η (margin z u₀) n * (t : ℝ) := by
      have := mul_nonneg hc0 ht
      linarith
    have h := rate_step ha hc0 hcR ih (logisticLoss_gdLogistic_succ_le z hz hu₀ hγ hη hη1 t)
    have hcast : (1 + rateB η (margin z u₀) n * ((t + 1 : ℕ) : ℝ))
        = 1 + rateB η (margin z u₀) n * (t : ℝ) + rateB η (margin z u₀) n := by
      push_cast
      ring
    rw [hcast]
    exact h

/-- **The logistic loss tends to zero along gradient descent.** -/
theorem tendsto_logisticLoss_gdLogistic [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    Tendsto (fun t => logisticLoss z (gdLogistic z η t)) atTop (𝓝 0) := by
  have hc0 := rateB_pos hη hγ n
  have hc1 := rateB_le_one hη hη1 hγ (margin_le_one z hz hu₀) n
  have hlim : Tendsto (fun t : ℕ => (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1)))
      atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (rateB η (margin z u₀) n)⁻¹
    rwa [mul_zero] at h
  have hbound : ∀ t : ℕ, logisticLoss z (gdLogistic z η t)
      ≤ (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1)) := by
    intro t
    have hrate := one_add_mul_logisticLoss_gdLogistic_le z hz hu₀ hγ hη hη1 t
    have hR0 := (logisticLoss_pos z (gdLogistic z η t)).le
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hpos : 0 < rateB η (margin z u₀) n * ((t : ℝ) + 1) := mul_pos hc0 ht
    have hle : rateB η (margin z u₀) n * ((t : ℝ) + 1) * logisticLoss z (gdLogistic z η t)
        ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc1) hR0]
    have hfac : 0 ≤ (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1)) :=
      mul_nonneg (inv_nonneg.mpr hc0.le) (div_nonneg zero_le_one ht.le)
    calc logisticLoss z (gdLogistic z η t)
        = (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1))
            * (rateB η (margin z u₀) n * ((t : ℝ) + 1) * logisticLoss z (gdLogistic z η t)) := by
          rw [one_div, ← mul_inv, inv_mul_cancel_left₀ hpos.ne']
      _ ≤ (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hle hfac
      _ = (rateB η (margin z u₀) n)⁻¹ * (1 / ((t : ℝ) + 1)) := mul_one _
  exact squeeze_zero (fun t => (logisticLoss_pos z (gdLogistic z η t)).le) hbound hlim

/-- **M3b.1 is proved.** -/
theorem m3b_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3b_1 z :=
  fun hz hsep _ hη hη1 => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_logisticLoss_gdLogistic z hz hu₀ hγ hη hη1

end ImplicitBias
