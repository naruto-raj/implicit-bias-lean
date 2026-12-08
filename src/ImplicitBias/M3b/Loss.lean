/-
# M3b proofs, part 1: estimates for the logistic loss

Write `ℓ s = log (1 + exp s)` (`logi`) and `σ s = exp s / (1 + exp s)` (`sigm`) for one sample,
`R w = logisticLoss z w`, `G w = gradLogisticLoss z w`, and `Q w = avgSigm z w`, the average of
`σ` over the samples. For the exponential loss `Q = R`; here they differ, and the facts below
control the difference. This file follows `docs/proof-M3b.md`:

* four facts about one sample: `σ ≤ ℓ`, `ℓ - σ ≤ ℓ σ`, `exp s ≤ ℓ (1 + exp s)`, and
  `ℓ (s + δ) ≤ ℓ s + σ s (δ + ¾ δ²)` for `|δ| ≤ 1`;
* Lemma B′: `‖G‖ ≤ Q`, `margin u · Q ≤ -⟪u, G⟫`, `Q ≤ R`, `R - Q ≤ n R Q`, a margin bound, and
  `exp (-‖w‖) / 2 ≤ R`;
* Lemma C′: `R (w + v) ≤ R w + ⟪G w, v⟫ + ¾ ‖v‖² Q w` for `‖v‖ ≤ 1`.
-/
import ImplicitBias.Spec.M3b
import ImplicitBias.M3a.Loss

namespace ImplicitBias

/-! ### One sample -/

/-- The logistic loss of one sample, `log (1 + exp s)`. -/
noncomputable def logi (s : ℝ) : ℝ := Real.log (1 + Real.exp s)

/-- Its derivative, `exp s / (1 + exp s)`. -/
noncomputable def sigm (s : ℝ) : ℝ := Real.exp s / (1 + Real.exp s)

theorem one_add_exp_pos (s : ℝ) : 0 < 1 + Real.exp s := by
  have := Real.exp_pos s
  linarith

theorem sigm_pos (s : ℝ) : 0 < sigm s := div_pos (Real.exp_pos s) (one_add_exp_pos s)

theorem sigm_le_one (s : ℝ) : sigm s ≤ 1 := by
  have h : Real.exp s / (1 + Real.exp s) < 1 := (div_lt_one (one_add_exp_pos s)).mpr (by linarith)
  exact h.le

theorem logi_pos (s : ℝ) : 0 < logi s := by
  have := Real.exp_pos s
  exact Real.log_pos (by linarith)

theorem exp_logi (s : ℝ) : Real.exp (logi s) = 1 + Real.exp s := Real.exp_log (one_add_exp_pos s)

/-- `ℓ s ≤ exp s`. -/
theorem logi_le_exp (s : ℝ) : logi s ≤ Real.exp s := by
  have h := Real.log_le_sub_one_of_pos (one_add_exp_pos s)
  unfold logi
  linarith

/-- **Fact 1.** `σ s ≤ ℓ s`. -/
theorem sigm_le_logi (s : ℝ) : sigm s ≤ logi s := by
  have h0 := one_add_exp_pos s
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at h1
  have hi : (1 + Real.exp s) * (1 + Real.exp s)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  unfold sigm logi
  rw [div_eq_mul_inv]
  linarith

/-- **Fact 2.** `ℓ s - σ s ≤ ℓ s · σ s`. -/
theorem logi_sub_sigm_le (s : ℝ) : logi s - sigm s ≤ logi s * sigm s := by
  have h0 := one_add_exp_pos s
  have hi : (1 + Real.exp s) * (1 + Real.exp s)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have h2 := mul_nonneg (inv_pos.mpr h0).le (sub_nonneg.mpr (logi_le_exp s))
  have hl : logi s * ((1 + Real.exp s) * (1 + Real.exp s)⁻¹) = logi s := by rw [hi, mul_one]
  unfold sigm
  rw [div_eq_mul_inv]
  linarith

/-- **Fact 3.** `exp s ≤ ℓ s · (1 + exp s)`. -/
theorem exp_le_logi_mul (s : ℝ) : Real.exp s ≤ logi s * (1 + Real.exp s) :=
  (div_le_iff₀ (one_add_exp_pos s)).mp (sigm_le_logi s)

/-- **Fact 4.** `ℓ (s + δ) ≤ ℓ s + σ s · (δ + ¾ δ²)` for `|δ| ≤ 1`. -/
theorem logi_add_le (s : ℝ) {δ : ℝ} (hδ : |δ| ≤ 1) :
    logi (s + δ) ≤ logi s + sigm s * (δ + 3 / 4 * δ ^ 2) := by
  have h0 := one_add_exp_pos s
  have hA := one_add_exp_pos (s + δ)
  have h := Real.log_le_sub_one_of_pos (div_pos hA h0)
  rw [Real.log_div hA.ne' h0.ne', div_eq_mul_inv, Real.exp_add] at h
  have hi : (1 + Real.exp s) * (1 + Real.exp s)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have he := exp_le_one_add_add_sq hδ
  have hpos : 0 ≤ Real.exp s * (1 + Real.exp s)⁻¹ :=
    mul_nonneg (Real.exp_pos s).le (inv_pos.mpr h0).le
  have hm := mul_le_mul_of_nonneg_left he hpos
  unfold logi sigm
  rw [div_eq_mul_inv, Real.exp_add]
  linarith

/-- `exp (-a) / 2 ≤ ℓ s` whenever `-a ≤ s` and `0 ≤ a`. -/
theorem half_exp_neg_le_logi {s a : ℝ} (ha : 0 ≤ a) (h : -a ≤ s) : Real.exp (-a) / 2 ≤ logi s := by
  have h0 := one_add_exp_pos (-a)
  have hmono : logi (-a) ≤ logi s := by
    have := Real.exp_le_exp.mpr h
    exact Real.log_le_log h0 (by linarith)
  have he1 : Real.exp (-a) ≤ 1 := by
    have := Real.exp_le_exp.mpr (neg_nonpos.mpr ha)
    rwa [Real.exp_zero] at this
  have hp := Real.exp_pos (-a)
  have hhalf : Real.exp (-a) / 2 ≤ sigm (-a) := by
    unfold sigm
    rw [le_div_iff₀ h0]
    nlinarith
  have := sigm_le_logi (-a)
  linarith

/-! ### The loss -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- `Q w`: the average of `σ ⟪w, z i⟫` over the samples. -/
noncomputable def avgSigm (z : Fin n → V) (w : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, sigm (inner ℝ w (z i))

theorem logisticLoss_eq (z : Fin n → V) (w : V) :
    logisticLoss z w = (n : ℝ)⁻¹ * ∑ i, logi (inner ℝ w (z i)) := rfl

theorem gradLogisticLoss_eq (z : Fin n → V) (w : V) :
    gradLogisticLoss z w = (n : ℝ)⁻¹ • ∑ i, sigm (inner ℝ w (z i)) • z i := rfl

/-- An average of numbers that are at most one is at most one. -/
theorem inv_mul_sum_le_one [NeZero n] (f : Fin n → ℝ) (h : ∀ i, f i ≤ 1) :
    (n : ℝ)⁻¹ * ∑ i, f i ≤ 1 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : ∑ i, f i ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  calc (n : ℝ)⁻¹ * ∑ i, f i ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le)
    _ = 1 := inv_mul_cancel₀ hn.ne'

/-- An average of positive numbers is positive. -/
theorem inv_mul_sum_pos [NeZero n] (f : Fin n → ℝ) (h : ∀ i, 0 < f i) :
    0 < (n : ℝ)⁻¹ * ∑ i, f i := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : 0 < ∑ i, f i :=
    Finset.sum_pos (fun i _ => h i) ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  exact mul_pos (inv_pos.mpr hn) hs

theorem logisticLoss_pos [NeZero n] (z : Fin n → V) (w : V) : 0 < logisticLoss z w := by
  rw [logisticLoss_eq]
  exact inv_mul_sum_pos _ fun i => logi_pos _

theorem avgSigm_pos [NeZero n] (z : Fin n → V) (w : V) : 0 < avgSigm z w := by
  unfold avgSigm
  exact inv_mul_sum_pos _ fun i => sigm_pos _

theorem avgSigm_le_one [NeZero n] (z : Fin n → V) (w : V) : avgSigm z w ≤ 1 := by
  unfold avgSigm
  exact inv_mul_sum_le_one _ fun i => sigm_le_one _

/-- The loss at `0` is at most one (it is `log 2`). -/
theorem logisticLoss_zero_le [NeZero n] (z : Fin n → V) : logisticLoss z 0 ≤ 1 := by
  rw [logisticLoss_eq]
  refine inv_mul_sum_le_one _ fun i => ?_
  show logi (inner ℝ 0 (z i)) ≤ 1
  rw [inner_zero_left]
  have := logi_le_exp 0
  rwa [Real.exp_zero] at this

/-- `n R w` is the plain sum of the per-sample losses. -/
theorem natCast_mul_logisticLoss [NeZero n] (z : Fin n → V) (w : V) :
    (n : ℝ) * logisticLoss z w = ∑ i, logi (inner ℝ w (z i)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [logisticLoss_eq, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- Each per-sample loss is at most `n R w`. -/
theorem logi_le_natCast_mul_logisticLoss [NeZero n] (z : Fin n → V) (w : V) (i : Fin n) :
    logi (inner ℝ w (z i)) ≤ (n : ℝ) * logisticLoss z w := by
  rw [natCast_mul_logisticLoss]
  exact Finset.single_le_sum (f := fun j => logi (inner ℝ w (z j)))
    (fun j _ => (logi_pos _).le) (Finset.mem_univ i)

/-- **Lemma B′.2.** `‖G w‖ ≤ Q w`. -/
theorem norm_gradLogisticLoss_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w : V) :
    ‖gradLogisticLoss z w‖ ≤ avgSigm z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [gradLogisticLoss_eq]
  unfold avgSigm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ?_ hn
  calc ‖∑ i, sigm (inner ℝ w (z i)) • z i‖
      ≤ ∑ i, ‖sigm (inner ℝ w (z i)) • z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, sigm (inner ℝ w (z i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sigm_pos _)]
        calc sigm (inner ℝ w (z i)) * ‖z i‖
            ≤ sigm (inner ℝ w (z i)) * 1 :=
              mul_le_mul_of_nonneg_left (hz i) (sigm_pos _).le
          _ = sigm (inner ℝ w (z i)) := mul_one _

/-- **Lemma B′.3.** `margin z u * Q w ≤ -⟪u, G w⟫` for every `u`. -/
theorem margin_mul_avgSigm_le [NeZero n] (z : Fin n → V) (u w : V) :
    margin z u * avgSigm z w ≤ -inner ℝ u (gradLogisticLoss z w) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      margin z u * sigm (inner ℝ w (z i))
        ≤ -inner ℝ u (sigm (inner ℝ w (z i)) • z i) := by
    intro i _
    rw [real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left (margin_le z u i) (sigm_pos (inner ℝ w (z i))).le]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  rw [gradLogisticLoss_eq]
  unfold avgSigm
  rw [real_inner_smul_right, inner_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-- **Lemma B′.3, as a norm bound.** `γ Q w ≤ ‖G w‖`. -/
theorem margin_mul_avgSigm_le_norm [NeZero n] (z : Fin n → V) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (w : V) :
    margin z u₀ * avgSigm z w ≤ ‖gradLogisticLoss z w‖ := by
  have h1 := margin_mul_avgSigm_le z u₀ w
  have h2 := abs_real_inner_le_norm u₀ (gradLogisticLoss z w)
  have h3 := neg_abs_le (inner ℝ u₀ (gradLogisticLoss z w))
  obtain ⟨hnorm, _⟩ := hu₀
  rw [hnorm, one_mul] at h2
  linarith

/-- **Lemma B′.4.** `Q w ≤ R w`. -/
theorem avgSigm_le_logisticLoss (z : Fin n → V) (w : V) : avgSigm z w ≤ logisticLoss z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  rw [logisticLoss_eq]
  unfold avgSigm
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => sigm_le_logi _) hn

/-- **Lemma B′.5.** `R w - Q w ≤ n · R w · Q w`. -/
theorem logisticLoss_sub_avgSigm_le [NeZero n] (z : Fin n → V) (w : V) :
    logisticLoss z w - avgSigm z w ≤ (n : ℝ) * logisticLoss z w * avgSigm z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      logi (inner ℝ w (z i))
        ≤ sigm (inner ℝ w (z i)) + (n : ℝ) * logisticLoss z w * sigm (inner ℝ w (z i)) := by
    intro i _
    have h1 := logi_sub_sigm_le (inner ℝ w (z i))
    have h2 := mul_le_mul_of_nonneg_right (logi_le_natCast_mul_logisticLoss z w i)
      (sigm_pos (inner ℝ w (z i))).le
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum hn
  rw [← logisticLoss_eq z w] at hm
  unfold avgSigm
  linarith

/-- **Lemma B′.5, second form.** If `R w ≤ 1` then `R w ≤ (1 + n) Q w`. -/
theorem logisticLoss_le_mul_avgSigm [NeZero n] (z : Fin n → V) (w : V)
    (hR : logisticLoss z w ≤ 1) : logisticLoss z w ≤ (1 + (n : ℝ)) * avgSigm z w := by
  have h := logisticLoss_sub_avgSigm_le z w
  have hq := (avgSigm_pos z w).le
  have hnq : 0 ≤ (n : ℝ) * avgSigm z w := mul_nonneg (Nat.cast_nonneg n) hq
  nlinarith [mul_le_mul_of_nonneg_left hR hnq]

/-- **Lemma B′.6.** If `R w ≤ 1` then `-log (R w) - log n - n ≤ margin z w`. -/
theorem neg_log_logisticLoss_le_margin [NeZero n] (z : Fin n → V) (w : V)
    (hR : logisticLoss z w ≤ 1) :
    -Real.log (logisticLoss z w) - Real.log (n : ℝ) - (n : ℝ) ≤ margin z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hRpos := logisticLoss_pos z w
  rw [le_margin_iff]
  intro i
  have hl := logi_le_natCast_mul_logisticLoss z w i
  have hln : logi (inner ℝ w (z i)) ≤ (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hR hn.le
    linarith
  have h1 := exp_le_logi_mul (inner ℝ w (z i))
  rw [← exp_logi (inner ℝ w (z i))] at h1
  have h2 : logi (inner ℝ w (z i)) * Real.exp (logi (inner ℝ w (z i)))
      ≤ (n : ℝ) * logisticLoss z w * Real.exp (n : ℝ) :=
    mul_le_mul hl (Real.exp_le_exp.mpr hln) (Real.exp_pos _).le (mul_pos hn hRpos).le
  have h3 := Real.log_le_log (Real.exp_pos (inner ℝ w (z i))) (le_trans h1 h2)
  rw [Real.log_exp, Real.log_mul (mul_pos hn hRpos).ne' (Real.exp_pos _).ne',
    Real.log_mul hn.ne' hRpos.ne', Real.log_exp] at h3
  linarith

/-- **Lemma B′.7.** `exp (-‖w‖) / 2 ≤ R w`. -/
theorem half_exp_neg_norm_le_logisticLoss [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    (w : V) : Real.exp (-‖w‖) / 2 ≤ logisticLoss z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (-‖w‖) / 2 ≤ logi (inner ℝ w (z i)) := by
    intro i _
    refine half_exp_neg_le_logi (norm_nonneg w) ?_
    have h1 := abs_real_inner_le_norm w (z i)
    have h2 : ‖w‖ * ‖z i‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 := neg_abs_le (inner ℝ w (z i))
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [logisticLoss_eq]
  calc Real.exp (-‖w‖) / 2 = (n : ℝ)⁻¹ * ((n : ℝ) * (Real.exp (-‖w‖) / 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ i, logi (inner ℝ w (z i)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)

/-- **Lemma C′ (smoothness).** For `‖v‖ ≤ 1`,
`R (w + v) ≤ R w + ⟪G w, v⟫ + ¾ ‖v‖² Q w`. -/
theorem logisticLoss_add_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w v : V) (hv : ‖v‖ ≤ 1) :
    logisticLoss z (w + v)
      ≤ logisticLoss z w + inner ℝ (gradLogisticLoss z w) v + 3 / 4 * ‖v‖ ^ 2 * avgSigm z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      logi (inner ℝ (w + v) (z i))
        ≤ logi (inner ℝ w (z i)) + inner ℝ (sigm (inner ℝ w (z i)) • z i) v
          + 3 / 4 * ‖v‖ ^ 2 * sigm (inner ℝ w (z i)) := by
    intro i _
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have hs : |inner ℝ v (z i)| ≤ 1 := le_trans h3 hv
    have hs2 : (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := by
      calc (inner ℝ v (z i)) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h4 := logi_add_le (inner ℝ w (z i)) hs
    have hpos := (sigm_pos (inner ℝ w (z i))).le
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [mul_le_mul_of_nonneg_left hs2 hpos]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [logisticLoss_eq, logisticLoss_eq, gradLogisticLoss_eq]
  unfold avgSigm
  rw [real_inner_smul_left, sum_inner]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

end ImplicitBias
