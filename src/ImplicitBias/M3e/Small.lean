/-
# M3e proofs, part 2: the logistic loss from a start with small loss (data of norm at most 1)

Write `w_t` for gradient descent from `w₀`, `R_t` for the logistic loss at `w_t`, `Q_t` for
the average derivative, `γ` for the margin of the max-margin direction, and `K = R_0`.
Assume `‖z i‖ ≤ 1`, `η > 0` and `η K ≤ 1`. There is no other condition on `η`.

* one step: if `η Q w ≤ 1` then `R (w - η G w) ≤ R w - (η/4) ‖G w‖²` (the step has length
  `η ‖G w‖ ≤ η Q w ≤ 1`, so the local bound of M3b applies);
* since `Q ≤ R`, the loss never exceeds `K`, and `η Q_t ≤ η R_t ≤ 1` for all `t`;
* `R ≤ (1 + n K) Q` gives `R_{t+1} ≤ R_t - c R_t²` with `c = (η γ² / 4) / (1 + n K)²`, so
  `R_t → 0`;
* the potential `log R_t + γ ‖w_t‖ + (4 n + 3 η) R_t` does not increase;
* hence `γ ‖w_t‖ - C ≤ margin z w_t` with `C = |P| + log n + n K`, `P` the starting value of
  the potential, and the direction converges by `tendsto_direction_of_margin`.

These are M3e.0 and M3e.1 for data of norm at most `1`; `ImplicitBias/M3e/Wide.lean` removes
the norm bound by rescaling.
-/
import ImplicitBias.M3c.LogisticFrom

open Filter Topology

namespace ImplicitBias

/-- One step of the potential argument for the logistic loss, for any step size. `L` stands
for `log R' - log R`, `g` for the gradient norm, `a`, `a'` for the norms of consecutive
iterates, `N` for the number of samples. -/
theorem potential_stepC {γ η R R' Q g a a' L N : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hR : 0 < R) (hQ : 0 < Q) (hQR : Q ≤ R) (hgap : R - Q ≤ N * R * Q) (hN : 0 ≤ N)
    (hL : R * L ≤ R' - R)
    (h1 : R' ≤ R + -(η * g ^ 2) + 3 / 4 * (η * g) ^ 2 * Q)
    (h2 : R' ≤ R - η / 4 * g ^ 2) (h3 : γ * Q ≤ g) (hg : 0 ≤ g) (h5 : a' ≤ a + η * g) :
    L + γ * (a' - a) + (4 * N + 3 * η) * (R' - R) ≤ 0 := by
  have hA := mul_le_mul_of_nonneg_left hL hQ.le
  have hB := mul_le_mul_of_nonneg_left h1 hQ.le
  have hC := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hR.le hη.le) hg)
  have h5' : a' - a ≤ η * g := by linarith
  have hD := mul_le_mul_of_nonneg_left h5' (mul_nonneg (mul_nonneg hγ.le hQ.le) hR.le)
  have h4N : 0 ≤ 4 * N + 3 * η := by linarith
  have hE := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h4N hQ.le) hR.le)
  have hηg : 0 ≤ η * g ^ 2 := mul_nonneg hη.le (sq_nonneg g)
  have hF := mul_le_mul_of_nonneg_left hgap hηg
  have hH := mul_le_mul_of_nonneg_left hQR (mul_nonneg (sq_nonneg (η * g)) hQ.le)
  have key : Q * R * (L + γ * (a' - a) + (4 * N + 3 * η) * (R' - R)) ≤ Q * R * 0 := by
    nlinarith [hA, hB, hC, hD, hE, hF, hH]
  exact le_of_mul_le_mul_left key (mul_pos hQ hR)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### One step -/

/-- One step, sharp form: if `η Q w ≤ 1` then
`R (w - η G w) ≤ R w - η ‖G w‖² + ¾ (η ‖G w‖)² Q w`. -/
theorem logisticLoss_step_le_of_mul_le' [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (w : V) (hηQ : η * avgSigm z w ≤ 1) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w + -(η * ‖gradLogisticLoss z w‖ ^ 2)
        + 3 / 4 * (η * ‖gradLogisticLoss z w‖) ^ 2 * avgSigm z w := by
  have hG := norm_gradLogisticLoss_le z hz w
  have e2 : ‖-(η • gradLogisticLoss z w)‖ = η * ‖gradLogisticLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hv : ‖-(η • gradLogisticLoss z w)‖ ≤ 1 := by
    rw [e2]
    have hmul := mul_le_mul_of_nonneg_left hG hη.le
    linarith
  have e1 : inner ℝ (gradLogisticLoss z w) (-(η • gradLogisticLoss z w))
      = -(η * ‖gradLogisticLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := logisticLoss_add_le z hz w (-(η • gradLogisticLoss z w)) hv
  rw [← sub_eq_add_neg w (η • gradLogisticLoss z w), e1, e2] at h
  exact h

/-- **One step.** If `η Q w ≤ 1` then `R (w - η G w) ≤ R w - (η/4) ‖G w‖²`. -/
theorem logisticLoss_step_le_of_mul_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (w : V) (hηQ : η * avgSigm z w ≤ 1) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - η / 4 * ‖gradLogisticLoss z w‖ ^ 2 := by
  have h := logisticLoss_step_le_of_mul_le' z hz hη w hηQ
  have hp : 0 ≤ η * ‖gradLogisticLoss z w‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hηQ)]

/-- `η Q w ≤ 1` when `R w ≤ K` and `η K ≤ 1`. -/
theorem mul_avgSigm_le_one_of_le (z : Fin n → V) {η : ℝ} (hη : 0 < η) (w : V) {K : ℝ}
    (hR : logisticLoss z w ≤ K) (hK : η * K ≤ 1) : η * avgSigm z w ≤ 1 := by
  have h1 := avgSigm_le_logisticLoss z w
  have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hR) hη.le
  linarith

/-! ### Along gradient descent -/

/-- The loss never exceeds its starting value. -/
theorem logisticLoss_gdLogisticFrom_le_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (h0 : η * logisticLoss z w₀ ≤ 1) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ t) ≤ logisticLoss z w₀ := by
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have h := logisticLoss_step_le_of_mul_le z hz hη (gdLogisticFrom z η w₀ t)
      (mul_avgSigm_le_one_of_le z hη _ ih h0)
    rw [← gdLogisticFrom_succ] at h
    have hp : 0 ≤ η / 4 * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - c R_t²` with
`c = (η γ² / 4) / (1 + n R_0)²`. -/
theorem logisticLoss_gdLogisticFrom_succ_le_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V} (h0 : η * logisticLoss z w₀ ≤ 1) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ (t + 1))
      ≤ logisticLoss z (gdLogisticFrom z η w₀ t)
        - η * margin z u₀ ^ 2 / 4 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2
          * logisticLoss z (gdLogisticFrom z η w₀ t) ^ 2 := by
  have hle := logisticLoss_gdLogisticFrom_le_of_small z hz hη h0 t
  have h := logisticLoss_step_le_of_mul_le z hz hη (gdLogisticFrom z η w₀ t)
    (mul_avgSigm_le_one_of_le z hη _ hle h0)
  rw [← gdLogisticFrom_succ] at h
  have hB := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
  have hR0 := (logisticLoss_pos z (gdLogisticFrom z η w₀ t)).le
  have hQ0 := (avgSigm_pos z (gdLogisticFrom z η w₀ t)).le
  have hRQ := logisticLoss_le_mul_avgSigm_of_le z (gdLogisticFrom z η w₀ t) hle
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

/-- **The loss tends to zero** when `η R_0 ≤ 1`. -/
theorem tendsto_logisticLoss_gdLogisticFrom_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V} (h0 : η * logisticLoss z w₀ ≤ 1) :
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
    (fun t => logisticLoss_gdLogisticFrom_succ_le_of_small z hz hu₀ hγ hη h0 t)

/-- **The potential does not increase.** Along gradient descent from `w₀` with `η R_0 ≤ 1`,
`log R_t + γ ‖w_t‖ + (4 n + 3 η) R_t` stays below its value at `w₀`. -/
theorem potential_gdLogisticFrom_le_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V} (h0 : η * logisticLoss z w₀ ≤ 1) (t : ℕ) :
    Real.log (logisticLoss z (gdLogisticFrom z η w₀ t))
        + margin z u₀ * ‖gdLogisticFrom z η w₀ t‖
        + (4 * (n : ℝ) + 3 * η) * logisticLoss z (gdLogisticFrom z η w₀ t)
      ≤ Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
        + (4 * (n : ℝ) + 3 * η) * logisticLoss z w₀ := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have hR := logisticLoss_pos z (gdLogisticFrom z η w₀ t)
    have hR' := logisticLoss_pos z (gdLogisticFrom z η w₀ (t + 1))
    have hQ := avgSigm_pos z (gdLogisticFrom z η w₀ t)
    have hQR := avgSigm_le_logisticLoss z (gdLogisticFrom z η w₀ t)
    have hgap := logisticLoss_sub_avgSigm_le z (gdLogisticFrom z η w₀ t)
    have hηQ := mul_avgSigm_le_one_of_le z hη (gdLogisticFrom z η w₀ t)
      (logisticLoss_gdLogisticFrom_le_of_small z hz hη h0 t) h0
    have h1 := logisticLoss_step_le_of_mul_le' z hz hη (gdLogisticFrom z η w₀ t) hηQ
    rw [← gdLogisticFrom_succ] at h1
    have h2 := logisticLoss_step_le_of_mul_le z hz hη (gdLogisticFrom z η w₀ t) hηQ
    rw [← gdLogisticFrom_succ] at h2
    have h3 := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
    have h5 : ‖gdLogisticFrom z η w₀ (t + 1)‖
        ≤ ‖gdLogisticFrom z η w₀ t‖
          + η * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ := by
      rw [gdLogisticFrom_succ]
      have h := norm_sub_le (gdLogisticFrom z η w₀ t)
        (η • gradLogisticLoss z (gdLogisticFrom z η w₀ t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
    have hstep := potential_stepC hγ hη hR hQ hQR hgap hn0 (mul_log_sub_le hR hR') h1 h2
      h3 (norm_nonneg _) h5
    linarith

/-- **Margin of the iterates.** `γ ‖w_t‖ - C ≤ margin z w_t`, with
`C = |P| + log n + n R_0` and `P` the starting value of the potential. -/
theorem mul_norm_gdLogisticFrom_sub_le_margin_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V} (h0 : η * logisticLoss z w₀ ≤ 1) (t : ℕ) :
    margin z u₀ * ‖gdLogisticFrom z η w₀ t‖
        - (|Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
            + (4 * (n : ℝ) + 3 * η) * logisticLoss z w₀|
          + Real.log (n : ℝ) + (n : ℝ) * logisticLoss z w₀)
      ≤ margin z (gdLogisticFrom z η w₀ t) := by
  have hpot := potential_gdLogisticFrom_le_of_small z hz hu₀ hγ hη h0 t
  have hR := logisticLoss_pos z (gdLogisticFrom z η w₀ t)
  have hm := neg_log_logisticLoss_le_margin_of_le z (gdLogisticFrom z η w₀ t)
    (logisticLoss_gdLogisticFrom_le_of_small z hz hη h0 t)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4n : (0 : ℝ) ≤ 4 * (n : ℝ) + 3 * η := by linarith
  have hAR := mul_nonneg h4n hR.le
  have habs := le_abs_self (Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
    + (4 * (n : ℝ) + 3 * η) * logisticLoss z w₀)
  linarith

/-- **The direction converges** when `η R_0 ≤ 1`. -/
theorem tendsto_direction_gdLogisticFrom_of_small [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V} (h0 : η * logisticLoss z w₀ ≤ 1) :
    (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
      Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
        atTop (𝓝 u₀) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hC : 0 ≤ |Real.log (logisticLoss z w₀) + margin z u₀ * ‖w₀‖
        + (4 * (n : ℝ) + 3 * η) * logisticLoss z w₀|
      + Real.log (n : ℝ) + (n : ℝ) * logisticLoss z w₀ :=
    add_nonneg (add_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n))
      (mul_nonneg hn0 (logisticLoss_pos z w₀).le)
  have hloss := tendsto_logisticLoss_gdLogisticFrom_of_small z hz hu₀ hγ hη h0
  have hloss2 : Tendsto (fun t => 2 * logisticLoss z (gdLogisticFrom z η w₀ t)) atTop
      (𝓝 0) := by
    have h := hloss.const_mul 2
    rwa [mul_zero] at h
  exact tendsto_direction_of_margin z hu₀ hγ (gdLogisticFrom z η w₀) hC
    (fun t => mul_norm_gdLogisticFrom_sub_le_margin_of_small z hz hu₀ hγ hη h0 t)
    (R := fun t => 2 * logisticLoss z (gdLogisticFrom z η w₀ t))
    (fun t => by
      have h := half_exp_neg_norm_le_logisticLoss z hz (gdLogisticFrom z η w₀ t)
      show Real.exp (-‖gdLogisticFrom z η w₀ t‖)
        ≤ 2 * logisticLoss z (gdLogisticFrom z η w₀ t)
      linarith)
    hloss2

end ImplicitBias
