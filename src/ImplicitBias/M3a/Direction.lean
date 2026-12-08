/-
# M3a proofs, part 7: the direction of gradient descent converges (M3a.3)

Write `w_t` for the iterates, `R_t` for the loss at `w_t`, `G_t` for the gradient there,
`γ` for the margin of the max-margin direction `u₀`. For `0 < η ≤ 1` and `‖z i‖ ≤ 1`:

* **potential**: `γ² log R_t + γ³ ‖w_t‖ + 3 η R_t ≤ 3 η` for all `t` (one induction; the
  left side does not increase along gradient descent);
* hence `γ ‖w_t‖ - C ≤ margin z w_t` with `C = log n + 3 η / γ²`;
* `⟪u₀, w_t⟫ > 0` for `t ≥ 1`, so `w_t ≠ 0`;
* `exp (-‖w_t‖) ≤ R_t → 0` (M3a.2), so `‖w_t‖ → ∞`;
* Lemma A then gives `γ ‖w_t/‖w_t‖ - u₀‖² ≤ 4 C / ‖w_t‖ → 0`.

This proves the statement M3a.3 of `ImplicitBias/Spec/M3a.lean`.
-/
import ImplicitBias.M3a.Descent

open Filter Topology

namespace ImplicitBias

/-! ### Facts about real numbers -/

/-- `R (log R' - log R) ≤ R' - R` for positive `R`, `R'` (from `log x ≤ x - 1`). -/
theorem mul_log_sub_le {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    R * (Real.log R' - Real.log R) ≤ R' - R := by
  have h := Real.log_le_sub_one_of_pos (div_pos hR' hR)
  rw [Real.log_div hR'.ne' hR.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hR.le
  have e : R' / R * R = R' := div_mul_cancel₀ R' hR.ne'
  linarith

/-- One step of the potential argument. Here `L` stands for `log R' - log R`, `g` for the
gradient norm, `a`, `a'` for the norms of consecutive iterates. -/
theorem potential_step {γ η R R' g a a' L : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hR : 0 < R) (hL : R * L ≤ R' - R)
    (h1 : R' ≤ R + -(η * g ^ 2) + 3 / 4 * (η * g) ^ 2 * R)
    (h2 : R' ≤ R - η / 4 * g ^ 2) (h3 : γ * R ≤ g) (hg : 0 ≤ g) (h5 : a' ≤ a + η * g) :
    γ ^ 2 * L + γ ^ 3 * (a' - a) + 3 * η * (R' - R) ≤ 0 := by
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hA := mul_le_mul_of_nonneg_left hL hγ2
  have hB := mul_le_mul_of_nonneg_left h1 hγ2
  have h5' : a' - a ≤ η * g := by linarith
  have hC := mul_le_mul_of_nonneg_left h5' (mul_nonneg (pow_nonneg hγ.le 3) hR.le)
  have hD := mul_le_mul_of_nonneg_left h3 (mul_nonneg (mul_nonneg hγ2 hη.le) hg)
  have h3η : (0 : ℝ) ≤ 3 * η := by linarith
  have hE := mul_le_mul_of_nonneg_left h2 (mul_nonneg h3η hR.le)
  have hγ21 : γ ^ 2 ≤ 1 := by nlinarith
  have hF := mul_nonneg (sub_nonneg.mpr hγ21) (mul_nonneg (sq_nonneg (η * g)) hR.le)
  have key : R * (γ ^ 2 * L + γ ^ 3 * (a' - a) + 3 * η * (R' - R)) ≤ R * 0 := by
    nlinarith [hA, hB, hC, hD, hE, hF]
  exact le_of_mul_le_mul_left key hR

/-- Dividing the potential bound by `γ²`. Here `lR` stands for `log R`. -/
theorem potential_div {γ η a lR R D : ℝ} (hγ2 : 0 < γ ^ 2) (hD : D * γ ^ 2 = 3 * η)
    (hpot : γ ^ 2 * lR + γ ^ 3 * a + 3 * η * R ≤ 3 * η) (hηR : 0 ≤ 3 * η * R) :
    γ * a - D + lR ≤ 0 := by
  have key : γ ^ 2 * (γ * a - D + lR) ≤ γ ^ 2 * 0 := by nlinarith
  exact le_of_mul_le_mul_left key hγ2

theorem four_mul_mul_inv_mul {C x : ℝ} (hx : x ≠ 0) : 4 * (C * x⁻¹) * x = 4 * C := by
  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hx, mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### The potential -/

/-- One step of gradient descent, sharp form: if `R w ≤ 1` then
`R (w - η G w) ≤ R w - η ‖G w‖² + ¾ (η ‖G w‖)² R w`. -/
theorem expLoss_step_le' (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (w : V) (hR : expLoss z w ≤ 1) :
    expLoss z (w - η • gradExpLoss z w)
      ≤ expLoss z w + -(η * ‖gradExpLoss z w‖ ^ 2)
        + 3 / 4 * (η * ‖gradExpLoss z w‖) ^ 2 * expLoss z w := by
  have hG := norm_gradExpLoss_le z hz w
  have hG0 := norm_nonneg (gradExpLoss z w)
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
  exact h

/-- **The potential does not increase.**
`γ² log R_t + γ³ ‖w_t‖ + 3 η R_t ≤ 3 η` for all `t`. -/
theorem potential_gdExp_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (t : ℕ) :
    margin z u₀ ^ 2 * Real.log (expLoss z (gdExp z η t))
      + margin z u₀ ^ 3 * ‖gdExp z η t‖ + 3 * η * expLoss z (gdExp z η t) ≤ 3 * η := by
  have hγ1 := margin_le_one z hz hu₀
  induction t with
  | zero => simp [gdExp_zero, expLoss_zero]
  | succ t ih =>
    have hR := expLoss_pos z (gdExp z η t)
    have hR' := expLoss_pos z (gdExp z η (t + 1))
    have hR1 := expLoss_gdExp_le_one z hz hη hη1 t
    have h1 := expLoss_step_le' z hz hη hη1 (gdExp z η t) hR1
    rw [← gdExp_succ] at h1
    have h2 := expLoss_step_le z hz hη hη1 (gdExp z η t) hR1
    rw [← gdExp_succ] at h2
    have h3 := margin_mul_expLoss_le_norm z hu₀ (gdExp z η t)
    have h5 : ‖gdExp z η (t + 1)‖ ≤ ‖gdExp z η t‖ + η * ‖gradExpLoss z (gdExp z η t)‖ := by
      rw [gdExp_succ]
      have h := norm_sub_le (gdExp z η t) (η • gradExpLoss z (gdExp z η t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at h
    have hstep := potential_step hγ hγ1 hη hR (mul_log_sub_le hR hR') h1 h2 h3
      (norm_nonneg _) h5
    linarith

/-- **Margin of the iterates.** `γ ‖w_t‖ - C ≤ margin z w_t` with `C = log n + 3 η / γ²`. -/
theorem mul_norm_gdExp_sub_le_margin [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (t : ℕ) :
    margin z u₀ * ‖gdExp z η t‖ - (Real.log (n : ℝ) + 3 * η / margin z u₀ ^ 2)
      ≤ margin z (gdExp z η t) := by
  have hpot := potential_gdExp_le z hz hu₀ hγ hη hη1 t
  have hR := expLoss_pos z (gdExp z η t)
  have hm := neg_log_le_margin z (gdExp z η t)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Real.log_mul hn hR.ne'] at hm
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hD : 3 * η / margin z u₀ ^ 2 * margin z u₀ ^ 2 = 3 * η :=
    div_mul_cancel₀ (3 * η) hγ2.ne'
  have h3η : (0 : ℝ) ≤ 3 * η := by linarith
  have h := potential_div hγ2 hD hpot (mul_nonneg h3η hR.le)
  linarith

/-! ### The iterates are nonzero -/

/-- `⟪u₀, w_t⟫ + η γ R_t ≤ ⟪u₀, w_{t+1}⟫`. -/
theorem inner_gdExp_succ_ge [NeZero n] (z : Fin n → V) (u₀ : V) {η : ℝ} (hη : 0 < η)
    (t : ℕ) :
    inner ℝ u₀ (gdExp z η t) + η * (margin z u₀ * expLoss z (gdExp z η t))
      ≤ inner ℝ u₀ (gdExp z η (t + 1)) := by
  rw [gdExp_succ, inner_sub_right, real_inner_smul_right]
  have h := margin_mul_expLoss_le z u₀ (gdExp z η t)
  nlinarith [mul_le_mul_of_nonneg_left h hη.le]

theorem inner_gdExp_nonneg [NeZero n] (z : Fin n → V) {u₀ : V} (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (t : ℕ) : 0 ≤ inner ℝ u₀ (gdExp z η t) := by
  induction t with
  | zero => simp [gdExp_zero]
  | succ t ih =>
    have h := inner_gdExp_succ_ge z u₀ hη t
    have hp := mul_pos hη (mul_pos hγ (expLoss_pos z (gdExp z η t)))
    linarith

/-- The iterates are nonzero after the first step. -/
theorem gdExp_succ_ne_zero [NeZero n] (z : Fin n → V) {u₀ : V} (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (t : ℕ) : gdExp z η (t + 1) ≠ 0 := by
  intro h0
  have h := inner_gdExp_succ_ge z u₀ hη t
  have h1 := inner_gdExp_nonneg z hγ hη t
  have hp := mul_pos hη (mul_pos hγ (expLoss_pos z (gdExp z η t)))
  rw [h0, inner_zero_right] at h
  linarith

/-! ### Convergence of the direction -/

/-- **The direction converges to the max-margin direction.** -/
theorem tendsto_direction_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ t, margin z u₀ * ‖gdExp z η t‖ - C ≤ margin z (gdExp z η t))
    (hloss : Tendsto (fun t => expLoss z (gdExp z η t)) atTop (𝓝 0)) :
    Tendsto (fun t => (‖gdExp z η t‖)⁻¹ • gdExp z η t) atTop (𝓝 u₀) := by
  rw [Metric.tendsto_atTop] at hloss ⊢
  intro ε hε
  have hden : 0 < margin z u₀ * ε ^ 2 := mul_pos hγ (pow_pos hε 2)
  obtain ⟨N, hN⟩ := hloss (Real.exp (-(4 * C / (margin z u₀ * ε ^ 2)))) (Real.exp_pos _)
  refine ⟨N, fun t ht => ?_⟩
  have h1 := hN t ht
  rw [Real.dist_eq, sub_zero] at h1
  have h2 : Real.exp (-‖gdExp z η t‖) < Real.exp (-(4 * C / (margin z u₀ * ε ^ 2))) :=
    lt_of_le_of_lt (exp_neg_norm_le_expLoss z hz (gdExp z η t))
      (lt_of_le_of_lt (le_abs_self _) h1)
  have h3 : 4 * C / (margin z u₀ * ε ^ 2) < ‖gdExp z η t‖ := by
    have h := Real.exp_lt_exp.mp h2
    linarith
  have h40 : (0 : ℝ) ≤ 4 * C := by linarith
  have hwpos : 0 < ‖gdExp z η t‖ := lt_of_le_of_lt (div_nonneg h40 hden.le) h3
  have hw : ‖gdExp z η t‖ ≠ 0 := hwpos.ne'
  have h4 : 4 * C < ‖gdExp z η t‖ * (margin z u₀ * ε ^ 2) := (div_lt_iff₀ hden).mp h3
  have hinv : ‖gdExp z η t‖⁻¹ * ‖gdExp z η t‖ = 1 := inv_mul_cancel₀ hw
  have hinv0 : 0 ≤ ‖gdExp z η t‖⁻¹ := inv_nonneg.mpr hwpos.le
  have hunit : ‖‖gdExp z η t‖⁻¹ • gdExp z η t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, hinv]
  have hmul := mul_le_mul_of_nonneg_left (hm t) hinv0
  have hhom := mul_margin_le_margin_smul z (gdExp z η t) hinv0
  have hγinv : margin z u₀ * (‖gdExp z η t‖⁻¹ * ‖gdExp z η t‖) = margin z u₀ := by
    rw [hinv, mul_one]
  have hA0 : margin z u₀ - C * ‖gdExp z η t‖⁻¹
      ≤ margin z (‖gdExp z η t‖⁻¹ • gdExp z η t) := by linarith
  have hA := mul_norm_sub_sq_le z hu₀ hunit (mul_nonneg hC hinv0) hA0
  have hA1 := mul_le_mul_of_nonneg_right hA hwpos.le
  rw [four_mul_mul_inv_mul hw] at hA1
  have hlt : margin z u₀ * ‖gdExp z η t‖ * ‖‖gdExp z η t‖⁻¹ • gdExp z η t - u₀‖ ^ 2
      < margin z u₀ * ‖gdExp z η t‖ * ε ^ 2 := by linarith
  have hsq : ‖‖gdExp z η t‖⁻¹ • gdExp z η t - u₀‖ ^ 2 < ε ^ 2 :=
    lt_of_mul_lt_mul_left hlt (mul_nonneg hγ.le hwpos.le)
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **M3a.3 is proved.** -/
theorem m3a_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3a_3 z :=
  fun hz hsep η hη hη1 u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have h3η : (0 : ℝ) ≤ 3 * η := by linarith
    have hC : 0 ≤ Real.log (n : ℝ) + 3 * η / margin z u₀ ^ 2 :=
      add_nonneg (Real.log_natCast_nonneg n) (div_nonneg h3η (sq_nonneg _))
    refine ⟨fun t ht => ?_, ?_⟩
    · cases t with
      | zero => exact absurd ht (by norm_num)
      | succ s => exact gdExp_succ_ne_zero z hγ hη s
    · exact tendsto_direction_gdExp z hz hu₀ hγ hC
        (fun t => mul_norm_gdExp_sub_le_margin z hz hu₀ hγ hη hη1 t)
        (tendsto_expLoss_gdExp z hz hu₀ hγ hη hη1)

end ImplicitBias
