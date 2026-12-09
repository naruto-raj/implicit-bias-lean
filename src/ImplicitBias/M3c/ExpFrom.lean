/-
# M3c proofs, part 3: the exponential loss from any starting point (M3c.3, M3c.4)

Write `w_t` for gradient descent from `w₀`, `R_t` for the loss at `w_t`, `G_t` for the
gradient there, `γ` for the margin of the max-margin direction. Assume `‖z i‖ ≤ 1`, `η > 0`
and `η R_0 ≤ 1`.

* one step: if `η R w ≤ 1` then `R (w - η G w) ≤ R w - (η/4) ‖G w‖²` (the proof of M3a used
  `η ≤ 1` and `R ≤ 1` only through `η R ≤ 1`);
* hence `η R_t ≤ 1` for all `t`, and `R_{t+1} ≤ R_t - (η γ² / 4) R_t²`, so `R_t → 0`;
* the potential `γ² log R_t + γ³ ‖w_t‖ + 3 η R_t` does not increase, so it stays below its
  starting value `P`;
* hence `γ ‖w_t‖ - C ≤ margin z w_t` with `C = |P| / γ² + log n`;
* the direction then converges, by `tendsto_direction_of_margin`.

This proves the statements M3c.3 and M3c.4 of `ImplicitBias/Spec/M3c.lean`.
-/
import ImplicitBias.M3c.Generic
import ImplicitBias.M3c.Rates

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- One step of gradient descent, sharp form: if `η R w ≤ 1` then
`R (w - η G w) ≤ R w - η ‖G w‖² + ¾ (η ‖G w‖)² R w`. -/
theorem expLoss_step_le_of_mul_le' (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (w : V) (hηR : η * expLoss z w ≤ 1) :
    expLoss z (w - η • gradExpLoss z w)
      ≤ expLoss z w + -(η * ‖gradExpLoss z w‖ ^ 2)
        + 3 / 4 * (η * ‖gradExpLoss z w‖) ^ 2 * expLoss z w := by
  have hG := norm_gradExpLoss_le z hz w
  have e2 : ‖-(η • gradExpLoss z w)‖ = η * ‖gradExpLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hv : ‖-(η • gradExpLoss z w)‖ ≤ 1 := by
    rw [e2]
    have hmul := mul_le_mul_of_nonneg_left hG hη.le
    linarith
  have e1 : inner ℝ (gradExpLoss z w) (-(η • gradExpLoss z w))
      = -(η * ‖gradExpLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := expLoss_add_le z hz w (-(η • gradExpLoss z w)) hv
  rw [← sub_eq_add_neg w (η • gradExpLoss z w), e1, e2] at h
  exact h

/-- **One step of gradient descent.** If `η R w ≤ 1` then
`R (w - η G w) ≤ R w - (η/4) ‖G w‖²`. -/
theorem expLoss_step_le_of_mul_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (w : V) (hηR : η * expLoss z w ≤ 1) :
    expLoss z (w - η • gradExpLoss z w)
      ≤ expLoss z w - η / 4 * ‖gradExpLoss z w‖ ^ 2 := by
  have h := expLoss_step_le_of_mul_le' z hz hη w hηR
  have hp : 0 ≤ η * ‖gradExpLoss z w‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hηR)]

/-- `η R_t ≤ 1` persists along gradient descent. -/
theorem mul_expLoss_gdExpFrom_le_one (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) {w₀ : V} (h0 : η * expLoss z w₀ ≤ 1) (t : ℕ) :
    η * expLoss z (gdExpFrom z η w₀ t) ≤ 1 := by
  induction t with
  | zero =>
    rw [gdExpFrom_zero]
    exact h0
  | succ t ih =>
    have h := expLoss_step_le_of_mul_le z hz hη (gdExpFrom z η w₀ t) ih
    rw [← gdExpFrom_succ] at h
    have hp : 0 ≤ η / 4 * ‖gradExpLoss z (gdExpFrom z η w₀ t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hle : expLoss z (gdExpFrom z η w₀ (t + 1)) ≤ expLoss z (gdExpFrom z η w₀ t) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hη.le
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - (η γ² / 4) R_t²`. -/
theorem expLoss_gdExpFrom_succ_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (h0 : η * expLoss z w₀ ≤ 1) (t : ℕ) :
    expLoss z (gdExpFrom z η w₀ (t + 1))
      ≤ expLoss z (gdExpFrom z η w₀ t)
        - η * margin z u₀ ^ 2 / 4 * expLoss z (gdExpFrom z η w₀ t) ^ 2 := by
  have h := expLoss_step_le_of_mul_le z hz hη (gdExpFrom z η w₀ t)
    (mul_expLoss_gdExpFrom_le_one z hz hη h0 t)
  rw [← gdExpFrom_succ] at h
  have hB := margin_mul_expLoss_le_norm z hu₀ (gdExpFrom z η w₀ t)
  have hR0 := (expLoss_pos z (gdExpFrom z η w₀ t)).le
  have hsq : (margin z u₀ * expLoss z (gdExpFrom z η w₀ t)) ^ 2
      ≤ ‖gradExpLoss z (gdExpFrom z η w₀ t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le hR0) hB 2
  have hη4 : 0 ≤ η / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hη4]

/-- **The loss tends to zero along gradient descent from `w₀`.** -/
theorem tendsto_expLoss_gdExpFrom [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (h0 : η * expLoss z w₀ ≤ 1) :
    Tendsto (fun t => expLoss z (gdExpFrom z η w₀ t)) atTop (𝓝 0) := by
  have hc : 0 < η * margin z u₀ ^ 2 / 4 :=
    div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num)
  exact tendsto_zero_of_sub_sq (R := fun t => expLoss z (gdExpFrom z η w₀ t)) hc
    (fun t => expLoss_pos z (gdExpFrom z η w₀ t))
    (fun t => expLoss_gdExpFrom_succ_le z hz hu₀ hγ hη h0 t)

/-- **M3c.3 is proved.** -/
theorem m3c_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_3 z :=
  fun hz hsep _ _ hη h0 => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_expLoss_gdExpFrom z hz hu₀ hγ hη h0

/-- **The potential does not increase.** Along gradient descent from `w₀`,
`γ² log R_t + γ³ ‖w_t‖ + 3 η R_t` stays below its value at `w₀`. -/
theorem potential_gdExpFrom_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (h0 : η * expLoss z w₀ ≤ 1) (t : ℕ) :
    margin z u₀ ^ 2 * Real.log (expLoss z (gdExpFrom z η w₀ t))
        + margin z u₀ ^ 3 * ‖gdExpFrom z η w₀ t‖ + 3 * η * expLoss z (gdExpFrom z η w₀ t)
      ≤ margin z u₀ ^ 2 * Real.log (expLoss z w₀)
        + margin z u₀ ^ 3 * ‖w₀‖ + 3 * η * expLoss z w₀ := by
  have hγ1 := margin_le_one z hz hu₀
  induction t with
  | zero => exact le_of_eq (by rw [gdExpFrom_zero])
  | succ t ih =>
    have hR := expLoss_pos z (gdExpFrom z η w₀ t)
    have hR' := expLoss_pos z (gdExpFrom z η w₀ (t + 1))
    have hηR := mul_expLoss_gdExpFrom_le_one z hz hη h0 t
    have h1 := expLoss_step_le_of_mul_le' z hz hη (gdExpFrom z η w₀ t) hηR
    rw [← gdExpFrom_succ] at h1
    have h2 := expLoss_step_le_of_mul_le z hz hη (gdExpFrom z η w₀ t) hηR
    rw [← gdExpFrom_succ] at h2
    have h3 := margin_mul_expLoss_le_norm z hu₀ (gdExpFrom z η w₀ t)
    have h5 : ‖gdExpFrom z η w₀ (t + 1)‖
        ≤ ‖gdExpFrom z η w₀ t‖ + η * ‖gradExpLoss z (gdExpFrom z η w₀ t)‖ := by
      rw [gdExpFrom_succ]
      have h := norm_sub_le (gdExpFrom z η w₀ t) (η • gradExpLoss z (gdExpFrom z η w₀ t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
    have hstep := potential_step hγ hγ1 hη hR (mul_log_sub_le hR hR') h1 h2 h3
      (norm_nonneg _) h5
    linarith

/-- **Margin of the iterates.** `γ ‖w_t‖ - C ≤ margin z w_t`, with `C = |P| / γ² + log n`
and `P` the starting value of the potential. -/
theorem mul_norm_gdExpFrom_sub_le_margin [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    {w₀ : V} (h0 : η * expLoss z w₀ ≤ 1) (t : ℕ) :
    margin z u₀ * ‖gdExpFrom z η w₀ t‖
        - (|margin z u₀ ^ 2 * Real.log (expLoss z w₀)
            + margin z u₀ ^ 3 * ‖w₀‖ + 3 * η * expLoss z w₀| / margin z u₀ ^ 2
          + Real.log (n : ℝ))
      ≤ margin z (gdExpFrom z η w₀ t) := by
  have hpot := potential_gdExpFrom_le z hz hu₀ hγ hη h0 t
  have hR := expLoss_pos z (gdExpFrom z η w₀ t)
  have hm := neg_log_le_margin z (gdExpFrom z η w₀ t)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Real.log_mul hn hR.ne'] at hm
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hD : margin z u₀ ^ 2 * Real.log (expLoss z w₀)
        + margin z u₀ ^ 3 * ‖w₀‖ + 3 * η * expLoss z w₀
      ≤ |margin z u₀ ^ 2 * Real.log (expLoss z w₀)
          + margin z u₀ ^ 3 * ‖w₀‖ + 3 * η * expLoss z w₀| / margin z u₀ ^ 2
        * margin z u₀ ^ 2 := by
    rw [div_mul_cancel₀ _ hγ2.ne']
    exact le_abs_self _
  have h3η : (0 : ℝ) ≤ 3 * η := by linarith
  have h := potential_div' hγ2 hD hpot (mul_nonneg h3η hR.le)
  linarith

/-- **M3c.4 is proved.** -/
theorem m3c_4 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_4 z :=
  fun hz hsep w₀ η hη h0 u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hC : 0 ≤ |margin z u₀ ^ 2 * Real.log (expLoss z w₀)
          + margin z u₀ ^ 3 * ‖w₀‖ + 3 * η * expLoss z w₀| / margin z u₀ ^ 2
        + Real.log (n : ℝ) :=
      add_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _)) (Real.log_natCast_nonneg n)
    exact tendsto_direction_of_margin z hu₀ hγ (gdExpFrom z η w₀) hC
      (fun t => mul_norm_gdExpFrom_sub_le_margin z hz hu₀ hγ hη h0 t)
      (R := fun t => expLoss z (gdExpFrom z η w₀ t))
      (fun t => exp_neg_norm_le_expLoss z hz (gdExpFrom z η w₀ t))
      (tendsto_expLoss_gdExpFrom z hz hu₀ hγ hη h0)

end ImplicitBias
