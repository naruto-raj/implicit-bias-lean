/-
# M3b proofs, part 3: the direction of gradient descent converges (M3b.2)

Write `w_t` for the iterates, `R_t` for the logistic loss at `w_t`, `Q_t` for the average
derivative, `γ` for the margin of the max-margin direction `u₀`. For `0 < η ≤ 1`, `‖z i‖ ≤ 1`:

* **potential**: `log R_t + γ ‖w_t‖ + A R_t ≤ A` for all `t`, with `A = 4 n + 3` (one induction;
  the left side does not increase along gradient descent);
* hence `γ ‖w_t‖ - C ≤ margin z w_t` with `C = A + log n + n`;
* `⟪u₀, w_t⟫ > 0` for `t ≥ 1`, so `w_t ≠ 0`;
* `exp (-‖w_t‖) / 2 ≤ R_t → 0` (M3b.1), so `‖w_t‖ → ∞`;
* Lemma A then gives `γ ‖w_t/‖w_t‖ - u₀‖² ≤ 4 C / ‖w_t‖ → 0`.

This proves the statement M3b.2 of `ImplicitBias/Spec/M3b.lean`.
-/
import ImplicitBias.M3b.Descent
import ImplicitBias.M3a.Direction

open Filter Topology

namespace ImplicitBias

/-- One step of the potential argument for the logistic loss. `L` stands for
`log R' - log R`, `g` for the gradient norm, `a`, `a'` for the norms of consecutive iterates,
`N` for the number of samples. -/
theorem potential_stepB {γ η R R' Q g a a' L N : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hR : 0 < R) (hQ : 0 < Q) (hQR : Q ≤ R) (hgap : R - Q ≤ N * R * Q) (hN : 0 ≤ N)
    (hL : R * L ≤ R' - R)
    (h1 : R' ≤ R + -(η * g ^ 2) + 3 / 4 * (η * g) ^ 2 * Q)
    (h2 : R' ≤ R - η / 4 * g ^ 2) (h3 : γ * Q ≤ g) (hg : 0 ≤ g) (h5 : a' ≤ a + η * g) :
    L + γ * (a' - a) + (4 * N + 3) * (R' - R) ≤ 0 := by
  have hA := mul_le_mul_of_nonneg_left hL hQ.le
  have hB := mul_le_mul_of_nonneg_left h1 hQ.le
  have hC := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hR.le hη.le) hg)
  have h5' : a' - a ≤ η * g := by linarith
  have hD := mul_le_mul_of_nonneg_left h5' (mul_nonneg (mul_nonneg hγ.le hQ.le) hR.le)
  have h4N : 0 ≤ 4 * N + 3 := by linarith
  have hE := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg h4N hQ.le) hR.le)
  have hηg : 0 ≤ η * g ^ 2 := mul_nonneg hη.le (sq_nonneg g)
  have hF := mul_le_mul_of_nonneg_left hgap hηg
  have hηQ : η * Q ≤ R := by nlinarith [mul_nonneg hQ.le (sub_nonneg.mpr hη1)]
  have hH := mul_le_mul_of_nonneg_left hηQ (mul_nonneg hηg hQ.le)
  have key : Q * R * (L + γ * (a' - a) + (4 * N + 3) * (R' - R)) ≤ Q * R * 0 := by
    nlinarith [hA, hB, hC, hD, hE, hF, hH]
  exact le_of_mul_le_mul_left key (mul_pos hQ hR)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### The potential -/

/-- **The potential does not increase.**
`log R_t + γ ‖w_t‖ + (4 n + 3) R_t ≤ 4 n + 3` for all `t`. -/
theorem potential_gdLogistic_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (t : ℕ) :
    Real.log (logisticLoss z (gdLogistic z η t)) + margin z u₀ * ‖gdLogistic z η t‖
      + (4 * (n : ℝ) + 3) * logisticLoss z (gdLogistic z η t) ≤ 4 * (n : ℝ) + 3 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4n : (0 : ℝ) ≤ 4 * (n : ℝ) + 3 := by linarith
  induction t with
  | zero =>
    rw [gdLogistic_zero, norm_zero, mul_zero, add_zero]
    have h0 := logisticLoss_zero_le z
    have hl := Real.log_nonpos (logisticLoss_pos z 0).le h0
    nlinarith [mul_le_mul_of_nonneg_left h0 h4n]
  | succ t ih =>
    have hR := logisticLoss_pos z (gdLogistic z η t)
    have hR' := logisticLoss_pos z (gdLogistic z η (t + 1))
    have hQ := avgSigm_pos z (gdLogistic z η t)
    have hQR := avgSigm_le_logisticLoss z (gdLogistic z η t)
    have hgap := logisticLoss_sub_avgSigm_le z (gdLogistic z η t)
    have h1 := logisticLoss_step_le' z hz hη hη1 (gdLogistic z η t)
    rw [← gdLogistic_succ] at h1
    have h2 := logisticLoss_step_le z hz hη hη1 (gdLogistic z η t)
    rw [← gdLogistic_succ] at h2
    have h3 := margin_mul_avgSigm_le_norm z hu₀ (gdLogistic z η t)
    have h5 : ‖gdLogistic z η (t + 1)‖
        ≤ ‖gdLogistic z η t‖ + η * ‖gradLogisticLoss z (gdLogistic z η t)‖ := by
      rw [gdLogistic_succ]
      have h := norm_sub_le (gdLogistic z η t) (η • gradLogisticLoss z (gdLogistic z η t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
    have hstep := potential_stepB hγ hη hη1 hR hQ hQR hgap hn0 (mul_log_sub_le hR hR') h1 h2 h3
      (norm_nonneg _) h5
    linarith

/-- **Margin of the iterates.** `γ ‖w_t‖ - C ≤ margin z w_t` with `C = 4 n + 3 + log n + n`. -/
theorem mul_norm_gdLogistic_sub_le_margin [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (t : ℕ) :
    margin z u₀ * ‖gdLogistic z η t‖ - (4 * (n : ℝ) + 3 + Real.log (n : ℝ) + (n : ℝ))
      ≤ margin z (gdLogistic z η t) := by
  have hpot := potential_gdLogistic_le z hz hu₀ hγ hη hη1 t
  have hR := logisticLoss_pos z (gdLogistic z η t)
  have hm := neg_log_logisticLoss_le_margin z (gdLogistic z η t)
    (logisticLoss_gdLogistic_le_one z hz hη hη1 t)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h4n : (0 : ℝ) ≤ 4 * (n : ℝ) + 3 := by linarith
  have hAR := mul_nonneg h4n hR.le
  linarith

/-! ### The iterates are nonzero -/

/-- `⟪u₀, w_t⟫ + η γ Q_t ≤ ⟪u₀, w_{t+1}⟫`. -/
theorem inner_gdLogistic_succ_ge [NeZero n] (z : Fin n → V) (u₀ : V) {η : ℝ} (hη : 0 < η)
    (t : ℕ) :
    inner ℝ u₀ (gdLogistic z η t) + η * (margin z u₀ * avgSigm z (gdLogistic z η t))
      ≤ inner ℝ u₀ (gdLogistic z η (t + 1)) := by
  rw [gdLogistic_succ, inner_sub_right, real_inner_smul_right]
  have h := margin_mul_avgSigm_le z u₀ (gdLogistic z η t)
  nlinarith [mul_le_mul_of_nonneg_left h hη.le]

theorem inner_gdLogistic_nonneg [NeZero n] (z : Fin n → V) {u₀ : V} (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (t : ℕ) : 0 ≤ inner ℝ u₀ (gdLogistic z η t) := by
  induction t with
  | zero => simp [gdLogistic_zero]
  | succ t ih =>
    have h := inner_gdLogistic_succ_ge z u₀ hη t
    have hp := mul_pos hη (mul_pos hγ (avgSigm_pos z (gdLogistic z η t)))
    linarith

/-- The iterates are nonzero after the first step. -/
theorem gdLogistic_succ_ne_zero [NeZero n] (z : Fin n → V) {u₀ : V} (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (t : ℕ) : gdLogistic z η (t + 1) ≠ 0 := by
  intro h0
  have h := inner_gdLogistic_succ_ge z u₀ hη t
  have h1 := inner_gdLogistic_nonneg z hγ hη t
  have hp := mul_pos hη (mul_pos hγ (avgSigm_pos z (gdLogistic z η t)))
  rw [h0, inner_zero_right] at h
  linarith

/-! ### Convergence of the direction -/

/-- **The direction converges to the max-margin direction.** -/
theorem tendsto_direction_gdLogistic [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ t, margin z u₀ * ‖gdLogistic z η t‖ - C ≤ margin z (gdLogistic z η t))
    (hloss : Tendsto (fun t => logisticLoss z (gdLogistic z η t)) atTop (𝓝 0)) :
    Tendsto (fun t => (‖gdLogistic z η t‖)⁻¹ • gdLogistic z η t) atTop (𝓝 u₀) := by
  rw [Metric.tendsto_atTop] at hloss ⊢
  intro ε hε
  have hden : 0 < margin z u₀ * ε ^ 2 := mul_pos hγ (pow_pos hε 2)
  obtain ⟨N, hN⟩ := hloss (Real.exp (-(4 * C / (margin z u₀ * ε ^ 2))) / 2)
    (half_pos (Real.exp_pos _))
  refine ⟨N, fun t ht => ?_⟩
  have h1 := hN t ht
  rw [Real.dist_eq, sub_zero] at h1
  have h1' : logisticLoss z (gdLogistic z η t)
      < Real.exp (-(4 * C / (margin z u₀ * ε ^ 2))) / 2 := lt_of_le_of_lt (le_abs_self _) h1
  have h1'' := half_exp_neg_norm_le_logisticLoss z hz (gdLogistic z η t)
  have h2 : Real.exp (-‖gdLogistic z η t‖) < Real.exp (-(4 * C / (margin z u₀ * ε ^ 2))) := by
    linarith
  have h3 : 4 * C / (margin z u₀ * ε ^ 2) < ‖gdLogistic z η t‖ := by
    have h := Real.exp_lt_exp.mp h2
    linarith
  have h40 : (0 : ℝ) ≤ 4 * C := by linarith
  have hwpos : 0 < ‖gdLogistic z η t‖ := lt_of_le_of_lt (div_nonneg h40 hden.le) h3
  have hw : ‖gdLogistic z η t‖ ≠ 0 := hwpos.ne'
  have h4 : 4 * C < ‖gdLogistic z η t‖ * (margin z u₀ * ε ^ 2) := (div_lt_iff₀ hden).mp h3
  have hinv : ‖gdLogistic z η t‖⁻¹ * ‖gdLogistic z η t‖ = 1 := inv_mul_cancel₀ hw
  have hinv0 : 0 ≤ ‖gdLogistic z η t‖⁻¹ := inv_nonneg.mpr hwpos.le
  have hunit : ‖‖gdLogistic z η t‖⁻¹ • gdLogistic z η t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, hinv]
  have hmul := mul_le_mul_of_nonneg_left (hm t) hinv0
  have hhom := mul_margin_le_margin_smul z (gdLogistic z η t) hinv0
  have hγinv : margin z u₀ * (‖gdLogistic z η t‖⁻¹ * ‖gdLogistic z η t‖) = margin z u₀ := by
    rw [hinv, mul_one]
  have hA0 : margin z u₀ - C * ‖gdLogistic z η t‖⁻¹
      ≤ margin z (‖gdLogistic z η t‖⁻¹ • gdLogistic z η t) := by linarith
  have hA := mul_norm_sub_sq_le z hu₀ hunit (mul_nonneg hC hinv0) hA0
  have hA1 := mul_le_mul_of_nonneg_right hA hwpos.le
  rw [four_mul_mul_inv_mul hw] at hA1
  have hlt : margin z u₀ * ‖gdLogistic z η t‖
        * ‖‖gdLogistic z η t‖⁻¹ • gdLogistic z η t - u₀‖ ^ 2
      < margin z u₀ * ‖gdLogistic z η t‖ * ε ^ 2 := by linarith
  have hsq : ‖‖gdLogistic z η t‖⁻¹ • gdLogistic z η t - u₀‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left hlt (mul_nonneg hγ.le hwpos.le)
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **M3b.2 is proved.** -/
theorem m3b_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3b_2 z :=
  fun hz hsep η hη hη1 u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog := Real.log_natCast_nonneg n
    have hC : 0 ≤ 4 * (n : ℝ) + 3 + Real.log (n : ℝ) + (n : ℝ) := by linarith
    refine ⟨fun t ht => ?_, ?_⟩
    · cases t with
      | zero => exact absurd ht (by norm_num)
      | succ s => exact gdLogistic_succ_ne_zero z hγ hη s
    · exact tendsto_direction_gdLogistic z hz hu₀ hγ hC
        (fun t => mul_norm_gdLogistic_sub_le_margin z hz hu₀ hγ hη hη1 t)
        (tendsto_logisticLoss_gdLogistic z hz hu₀ hγ hη hη1)

end ImplicitBias
