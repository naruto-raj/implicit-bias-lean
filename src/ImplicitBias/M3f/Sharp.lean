/-
# M3f proofs: the sharp step-size condition for the logistic loss (M3f.0 to M3f.2)

Let `L` satisfy `(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`.

* the quadratic bound of `ImplicitBias/M3e/Smooth.lean`, applied to each sample and averaged,
  gives `R (w + v) ≤ R w + ⟪G w, v⟫ + L ‖v‖² / 8`, with no bound on the norms of the data;
* hence `R (w - η G w) ≤ R w - a ‖G w‖²` with `a = η (1 - η L / 8)`, positive when `η L < 8`;
* any step bound of this form with `a > 0` keeps the loss below its starting value `K` and
  gives `R_{t+1} ≤ R_t - c R_t²` with `c = a γ² / (1 + n K)²`, so `R_t → 0` (M3f.0);
* the data are finitely many vectors, so `‖z i‖ ≤ B` with `B = ∑ᵢ ‖z i‖`; since `R_t → 0`,
  `η B² R_T ≤ 1` for some `T`, M3e.1 applies to gradient descent started at `w_T`, and the
  direction of `t ↦ w_{t+T}` is the direction of `t ↦ w_t` (M3f.1);
* `L = B²` is valid when `‖z i‖ ≤ B` (M3f.2).
-/
import ImplicitBias.Spec.M3f
import ImplicitBias.M3e.Wide

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- **M3f.2 is proved.** `L = B²` is valid when `‖z i‖ ≤ B`. -/
theorem m3f_2 [NeZero n] (z : Fin n → V) : M3f_2 z :=
  fun B hz v => by
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        inner ℝ v (z i) ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2 := by
      intro i _
      have h1 := abs_real_inner_le_norm v (z i)
      have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * B := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
      have h3 : |inner ℝ v (z i)| ≤ ‖v‖ * B := le_trans h1 h2
      calc inner ℝ v (z i) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖v‖ * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = B ^ 2 * ‖v‖ ^ 2 := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    rw [inv_mul_cancel_left₀ hn.ne'] at h
    exact h

/-! ### One step -/

/-- **Smoothness with the constant `L`.** `R (w + v) ≤ R w + ⟪G w, v⟫ + L ‖v‖² / 8`. -/
theorem logisticLoss_add_le_of_quad (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, inner ℝ v (z i) ^ 2 ≤ L * ‖v‖ ^ 2) (w v : V) :
    logisticLoss z (w + v)
      ≤ logisticLoss z w + inner ℝ (gradLogisticLoss z w) v + L * ‖v‖ ^ 2 / 8 := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      logi (inner ℝ (w + v) (z i))
        ≤ logi (inner ℝ w (z i)) + inner ℝ (sigm (inner ℝ w (z i)) • z i) v
          + inner ℝ v (z i) ^ 2 / 8 := by
    intro i _
    have h4 := logi_le_add_sq (inner ℝ w (z i)) (inner ℝ w (z i) + inner ℝ v (z i))
    rw [add_sub_cancel_left] at h4
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [h4]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at hsum
  have h := mul_le_mul_of_nonneg_left hsum hn
  rw [mul_add, mul_add] at h
  have hLv := hL v
  rw [logisticLoss_eq, logisticLoss_eq, gradLogisticLoss_eq, real_inner_smul_left, sum_inner]
  nlinarith [h, hLv]

/-- **One step of gradient descent.** `R (w - η G w) ≤ R w - η (1 - η L / 8) ‖G w‖²`. -/
theorem logisticLoss_step_le_of_quad (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, inner ℝ v (z i) ^ 2 ≤ L * ‖v‖ ^ 2) {η : ℝ} (hη : 0 < η)
    (w : V) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - η * (1 - η * L / 8) * ‖gradLogisticLoss z w‖ ^ 2 := by
  have e2 : ‖-(η • gradLogisticLoss z w)‖ = η * ‖gradLogisticLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have e1 : inner ℝ (gradLogisticLoss z w) (-(η • gradLogisticLoss z w))
      = -(η * ‖gradLogisticLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := logisticLoss_add_le_of_quad z hL w (-(η • gradLogisticLoss z w))
  rw [← sub_eq_add_neg w (η • gradLogisticLoss z w), e1, e2] at h
  nlinarith [h]

/-! ### From a one-step bound to the loss tending to zero -/

/-- If every step lowers the loss by `a ‖G‖²` with `a ≥ 0`, the loss never exceeds its
starting value. -/
theorem logisticLoss_gdLogisticFrom_le_of_step (z : Fin n → V) {η a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ w : V, logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - a * ‖gradLogisticLoss z w‖ ^ 2) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ t) ≤ logisticLoss z w₀ := by
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have h := hstep (gdLogisticFrom z η w₀ t)
    rw [← gdLogisticFrom_succ] at h
    have hp : 0 ≤ a * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ ^ 2 :=
      mul_nonneg ha (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone**, from a one-step bound:
`R_{t+1} ≤ R_t - c R_t²` with `c = a γ² / (1 + n R_0)²`. -/
theorem logisticLoss_gdLogisticFrom_succ_le_of_step [NeZero n] (z : Fin n → V) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η a : ℝ} (ha : 0 ≤ a)
    (hstep : ∀ w : V, logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - a * ‖gradLogisticLoss z w‖ ^ 2) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ (t + 1))
      ≤ logisticLoss z (gdLogisticFrom z η w₀ t)
        - a * margin z u₀ ^ 2 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2
          * logisticLoss z (gdLogisticFrom z η w₀ t) ^ 2 := by
  have h := hstep (gdLogisticFrom z η w₀ t)
  rw [← gdLogisticFrom_succ] at h
  have hB := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
  have hR0 := (logisticLoss_pos z (gdLogisticFrom z η w₀ t)).le
  have hQ0 := (avgSigm_pos z (gdLogisticFrom z η w₀ t)).le
  have hRQ := logisticLoss_le_mul_avgSigm_of_le z (gdLogisticFrom z η w₀ t)
    (logisticLoss_gdLogisticFrom_le_of_step z ha hstep w₀ t)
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
  have haγ : 0 ≤ a * margin z u₀ ^ 2 := mul_nonneg ha (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hsqQ haγ, mul_le_mul_of_nonneg_left hsqG ha]

/-- **The loss tends to zero**, from a one-step bound with `a > 0`. -/
theorem tendsto_logisticLoss_gdLogisticFrom_of_step [NeZero n] (z : Fin n → V) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η a : ℝ} (ha : 0 < a)
    (hstep : ∀ w : V, logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - a * ‖gradLogisticLoss z w‖ ^ 2) (w₀ : V) :
    Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0) := by
  have hNK : 0 < 1 + (n : ℝ) * logisticLoss z w₀ := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have := mul_nonneg hn0 (logisticLoss_pos z w₀).le
    linarith
  have hc : 0 < a * margin z u₀ ^ 2 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2 :=
    mul_pos (mul_pos ha (pow_pos hγ 2)) (pow_pos (inv_pos.mpr hNK) 2)
  exact tendsto_zero_of_sub_sq (R := fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) hc
    (fun t => logisticLoss_pos z (gdLogisticFrom z η w₀ t))
    (fun t => logisticLoss_gdLogisticFrom_succ_le_of_step z hu₀ hγ ha.le hstep w₀ t)

/-! ### The statements -/

/-- **M3f.0 is proved.** -/
theorem m3f_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3f_0 z :=
  fun L hL hsep w₀ η hη h8 => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    have ha : 0 < η * (1 - η * L / 8) := mul_pos hη (by linarith)
    exact tendsto_logisticLoss_gdLogisticFrom_of_step z hu₀ hγ ha
      (fun w => logisticLoss_step_le_of_quad z hL hη w) w₀

/-- **M3f.1 is proved.** -/
theorem m3f_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3f_1 z :=
  fun L hL hsep w₀ η hη h8 u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have ha : 0 < η * (1 - η * L / 8) := mul_pos hη (by linarith)
    have hloss := Metric.tendsto_atTop.mp
      (tendsto_logisticLoss_gdLogisticFrom_of_step z hu₀ hγ ha
        (fun w => logisticLoss_step_le_of_quad z hL hη w) w₀)
    have hzB : ∀ i, ‖z i‖ ≤ ∑ j, ‖z j‖ := fun i =>
      Finset.single_le_sum (f := fun j => ‖z j‖) (fun j _ => norm_nonneg _)
        (Finset.mem_univ i)
    have hB := pos_of_separable_of_norm_le z hzB hsep
    have hηB : 0 < η * (∑ j, ‖z j‖) ^ 2 := mul_pos hη (pow_pos hB 2)
    obtain ⟨T, hT⟩ := hloss (η * (∑ j, ‖z j‖) ^ 2)⁻¹ (inv_pos.mpr hηB)
    have h1 := hT T (le_refl T)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : logisticLoss z (gdLogisticFrom z η w₀ T) < (η * (∑ j, ‖z j‖) ^ 2)⁻¹ :=
      lt_of_le_of_lt (le_abs_self _) h1
    have h0 : η * (∑ j, ‖z j‖) ^ 2 * logisticLoss z (gdLogisticFrom z η w₀ T) ≤ 1 := by
      have h3 := mul_lt_mul_of_pos_left h2 hηB
      rw [mul_inv_cancel₀ hηB.ne'] at h3
      exact h3.le
    have hsmall := m3e_1 z (∑ j, ‖z j‖) hzB hsep (gdLogisticFrom z η w₀ T) η hη h0 u₀ hu₀
    simp only [gdLogisticFrom_add' z η w₀ T] at hsmall
    obtain ⟨⟨T', hT'⟩, hdir⟩ := hsmall
    refine ⟨⟨T' + T, fun t ht => ?_⟩, ?_⟩
    · have hle : T ≤ t := by omega
      have h4 := hT' (t - T) (by omega)
      rwa [Nat.sub_add_cancel hle] at h4
    · exact (tendsto_add_atTop_iff_nat
        (f := fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t) T).mp hdir

end ImplicitBias
