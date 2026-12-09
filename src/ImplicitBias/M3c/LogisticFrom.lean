/-
# M3c proofs, part 4: the logistic loss from any starting point (M3c.5, M3c.6)

Write `w_t` for gradient descent from `w₀`, `R_t` for the logistic loss at `w_t`, `Q_t` for
the average derivative, `γ` for the margin of the max-margin direction, and `K = R_0`.
Assume `‖z i‖ ≤ 1` and `0 < η ≤ 1`.

* the one-step bound of M3b, `R (w - η G w) ≤ R w - (η/4) ‖G w‖²`, holds at every `w`, so
  `R_t ≤ K` for all `t`;
* `R - Q ≤ n R Q` gives `R ≤ (1 + n K) Q` whenever `R ≤ K`, hence
  `R_{t+1} ≤ R_t - c R_t²` with `c = (η γ² / 4) / (1 + n K)²`, so `R_t → 0`;
* the potential `log R_t + γ ‖w_t‖ + (4 n + 3) R_t` of M3b does not increase from any start,
  so it stays below its starting value `P`;
* `-log R - log n - n K ≤ margin z w` whenever `R w ≤ K`;
* hence `γ ‖w_t‖ - C ≤ margin z w_t` with `C = |P| + log n + n K`;
* the direction then converges, by `tendsto_direction_of_margin`.

This proves the statements M3c.5 and M3c.6 of `ImplicitBias/Spec/M3c.lean`.
-/
import ImplicitBias.M3c.Generic
import ImplicitBias.M3c.Rates
import ImplicitBias.M3b.Direction

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The loss never exceeds its starting value along gradient descent. -/
theorem logisticLoss_gdLogisticFrom_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ t) ≤ logisticLoss z w₀ := by
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have h := logisticLoss_step_le z hz hη hη1 (gdLogisticFrom z η w₀ t)
    rw [← gdLogisticFrom_succ] at h
    have hp : 0 ≤ η / 4 * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- If `R w ≤ K` then `R w ≤ (1 + n K) Q w`. -/
theorem logisticLoss_le_mul_avgSigm_of_le [NeZero n] (z : Fin n → V) (w : V) {K : ℝ}
    (hR : logisticLoss z w ≤ K) :
    logisticLoss z w ≤ (1 + (n : ℝ) * K) * avgSigm z w := by
  have h := logisticLoss_sub_avgSigm_le z w
  have hq := (avgSigm_pos z w).le
  have hnq : 0 ≤ (n : ℝ) * avgSigm z w := mul_nonneg (Nat.cast_nonneg n) hq
  nlinarith [mul_le_mul_of_nonneg_left hR hnq]

/-- If `R w ≤ K` then `-log (R w) - log n - n K ≤ margin z w`. -/
theorem neg_log_logisticLoss_le_margin_of_le [NeZero n] (z : Fin n → V) (w : V) {K : ℝ}
    (hR : logisticLoss z w ≤ K) :
    -Real.log (logisticLoss z w) - Real.log (n : ℝ) - (n : ℝ) * K ≤ margin z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hRpos := logisticLoss_pos z w
  rw [le_margin_iff]
  intro i
  have hl := logi_le_natCast_mul_logisticLoss z w i
  have hln : logi (inner ℝ w (z i)) ≤ (n : ℝ) * K := by
    have := mul_le_mul_of_nonneg_left hR hn.le
    linarith
  have h1 := exp_le_logi_mul (inner ℝ w (z i))
  rw [← exp_logi (inner ℝ w (z i))] at h1
  have h2 : logi (inner ℝ w (z i)) * Real.exp (logi (inner ℝ w (z i)))
      ≤ (n : ℝ) * logisticLoss z w * Real.exp ((n : ℝ) * K) :=
    mul_le_mul hl (Real.exp_le_exp.mpr hln) (Real.exp_pos _).le (mul_pos hn hRpos).le
  have h3 := Real.log_le_log (Real.exp_pos (inner ℝ w (z i))) (le_trans h1 h2)
  rw [Real.log_exp, Real.log_mul (mul_pos hn hRpos).ne' (Real.exp_pos _).ne',
    Real.log_mul hn.ne' hRpos.ne', Real.log_exp] at h3
  linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - c R_t²` with
`c = (η γ² / 4) / (1 + n R_0)²`. -/
theorem logisticLoss_gdLogisticFrom_succ_le [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ (t + 1))
      ≤ logisticLoss z (gdLogisticFrom z η w₀ t)
        - η * margin z u₀ ^ 2 / 4 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2
          * logisticLoss z (gdLogisticFrom z η w₀ t) ^ 2 := by
  have h := logisticLoss_step_le z hz hη hη1 (gdLogisticFrom z η w₀ t)
  rw [← gdLogisticFrom_succ] at h
  have hB := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
  have hR0 := (logisticLoss_pos z (gdLogisticFrom z η w₀ t)).le
  have hQ0 := (avgSigm_pos z (gdLogisticFrom z η w₀ t)).le
  have hRQ := logisticLoss_le_mul_avgSigm_of_le z (gdLogisticFrom z η w₀ t)
    (logisticLoss_gdLogisticFrom_le z hz hη hη1 w₀ t)
  have hNK : 0 < 1 + (n : ℝ) * logisticLoss z w₀ := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have := mul_nonneg hn0 (logisticLoss_pos z w₀).le
    linarith
  have hx : 0 < (1 + (n : ℝ) * logisticLoss z w₀)⁻¹ := inv_pos.mpr hNK
  have hq : (1 + (n : ℝ) * logisticLoss z w₀)⁻¹ * logisticLoss z (gdLogisticFrom z η w₀ t)
      ≤ avgSigm z (gdLogisticFrom z η w₀ t) := by
    have h1 := mul_le_mul_of_nonneg_left hRQ hx.le
    rwa [← mul_assoc, inv_mul_cancel₀ hNK.ne', one_mul] at h1
  have hsqQ : ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹
        * logisticLoss z (gdLogisticFrom z η w₀ t)) ^ 2
      ≤ avgSigm z (gdLogisticFrom z η w₀ t) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hx.le hR0) hq 2
  have hsqG : (margin z u₀ * avgSigm z (gdLogisticFrom z η w₀ t)) ^ 2
      ≤ ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le hQ0) hB 2
  have hη4 : 0 ≤ η / 4 := by linarith
  have hηγ : 0 ≤ η / 4 * margin z u₀ ^ 2 := mul_nonneg hη4 (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hsqQ hηγ, mul_le_mul_of_nonneg_left hsqG hη4]

/-- **The logistic loss tends to zero along gradient descent from `w₀`.** -/
theorem tendsto_logisticLoss_gdLogisticFrom [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (w₀ : V) :
    Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0) := by
  have hNK : 0 < 1 + (n : ℝ) * logisticLoss z w₀ := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have := mul_nonneg hn0 (logisticLoss_pos z w₀).le
    linarith
  have hc : 0 < η * margin z u₀ ^ 2 / 4 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2 :=
    mul_pos (div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num))
      (pow_pos (inv_pos.mpr hNK) 2)
  exact tendsto_zero_of_sub_sq (R := fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) hc
    (fun t => logisticLoss_pos z (gdLogisticFrom z η w₀ t))
    (fun t => logisticLoss_gdLogisticFrom_succ_le z hz hu₀ hγ hη hη1 w₀ t)

/-- **M3c.5 is proved.** -/
theorem m3c_5 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_5 z :=
  fun hz hsep w₀ _ hη hη1 => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_logisticLoss_gdLogisticFrom z hz hu₀ hγ hη hη1 w₀

/-- **The potential does not increase.** Along gradient descent from `w₀`,
`log R_t + γ ‖w_t‖ + (4 n + 3) R_t` stays below its value at `w₀`. -/
theorem potential_gdLogisticFrom_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (w₀ : V) (t : ℕ) :
    Real.log (logisticLoss z (gdLogisticFrom z η w₀ t))
        + margin z u₀ * ‖gdLogisticFrom z η w₀ t‖
        + (4 * (n : ℝ) + 3) * logisticLoss z (gdLogisticFrom z η w₀ t)
      ≤ Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
        + (4 * (n : ℝ) + 3) * logisticLoss z w₀ := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have hR := logisticLoss_pos z (gdLogisticFrom z η w₀ t)
    have hR' := logisticLoss_pos z (gdLogisticFrom z η w₀ (t + 1))
    have hQ := avgSigm_pos z (gdLogisticFrom z η w₀ t)
    have hQR := avgSigm_le_logisticLoss z (gdLogisticFrom z η w₀ t)
    have hgap := logisticLoss_sub_avgSigm_le z (gdLogisticFrom z η w₀ t)
    have h1 := logisticLoss_step_le' z hz hη hη1 (gdLogisticFrom z η w₀ t)
    rw [← gdLogisticFrom_succ] at h1
    have h2 := logisticLoss_step_le z hz hη hη1 (gdLogisticFrom z η w₀ t)
    rw [← gdLogisticFrom_succ] at h2
    have h3 := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
    have h5 : ‖gdLogisticFrom z η w₀ (t + 1)‖
        ≤ ‖gdLogisticFrom z η w₀ t‖
          + η * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ := by
      rw [gdLogisticFrom_succ]
      have h := norm_sub_le (gdLogisticFrom z η w₀ t)
        (η • gradLogisticLoss z (gdLogisticFrom z η w₀ t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
    have hstep := potential_stepB hγ hη hη1 hR hQ hQR hgap hn0 (mul_log_sub_le hR hR') h1 h2
      h3 (norm_nonneg _) h5
    linarith

/-- **Margin of the iterates.** `γ ‖w_t‖ - C ≤ margin z w_t`, with
`C = |P| + log n + n R_0` and `P` the starting value of the potential. -/
theorem mul_norm_gdLogisticFrom_sub_le_margin [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (w₀ : V) (t : ℕ) :
    margin z u₀ * ‖gdLogisticFrom z η w₀ t‖
        - (|Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
            + (4 * (n : ℝ) + 3) * logisticLoss z w₀|
          + Real.log (n : ℝ) + (n : ℝ) * logisticLoss z w₀)
      ≤ margin z (gdLogisticFrom z η w₀ t) := by
  have hpot := potential_gdLogisticFrom_le z hz hu₀ hγ hη hη1 w₀ t
  have hR := logisticLoss_pos z (gdLogisticFrom z η w₀ t)
  have hm := neg_log_logisticLoss_le_margin_of_le z (gdLogisticFrom z η w₀ t)
    (logisticLoss_gdLogisticFrom_le z hz hη hη1 w₀ t)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4n : (0 : ℝ) ≤ 4 * (n : ℝ) + 3 := by linarith
  have hAR := mul_nonneg h4n hR.le
  have habs := le_abs_self (Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
    + (4 * (n : ℝ) + 3) * logisticLoss z w₀)
  linarith

/-- **M3c.6 is proved.** -/
theorem m3c_6 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_6 z :=
  fun hz hsep w₀ η hη hη1 u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hC : 0 ≤ |Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
          + (4 * (n : ℝ) + 3) * logisticLoss z w₀|
        + Real.log (n : ℝ) + (n : ℝ) * logisticLoss z w₀ :=
      add_nonneg (add_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n))
        (mul_nonneg hn0 (logisticLoss_pos z w₀).le)
    have hloss := tendsto_logisticLoss_gdLogisticFrom z hz hu₀ hγ hη hη1 w₀
    have hloss2 : Tendsto (fun t => 2 * logisticLoss z (gdLogisticFrom z η w₀ t)) atTop
        (𝓝 0) := by
      have h := hloss.const_mul 2
      rwa [mul_zero] at h
    exact tendsto_direction_of_margin z hu₀ hγ (gdLogisticFrom z η w₀) hC
      (fun t => mul_norm_gdLogisticFrom_sub_le_margin z hz hu₀ hγ hη hη1 w₀ t)
      (R := fun t => 2 * logisticLoss z (gdLogisticFrom z η w₀ t))
      (fun t => by
        have h := half_exp_neg_norm_le_logisticLoss z hz (gdLogisticFrom z η w₀ t)
        show Real.exp (-‖gdLogisticFrom z η w₀ t‖)
          ≤ 2 * logisticLoss z (gdLogisticFrom z η w₀ t)
        linarith)
      hloss2

end ImplicitBias
