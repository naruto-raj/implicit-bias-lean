/-
# M3e proofs, part 3: step sizes up to the smoothness limit, and the statements M3e.0 to M3e.3

For data of norm at most `1` and `0 < η < 8`:

* one step: `R (w - η G w) ≤ R w - η (1 - η/8) ‖G w‖²` (`ImplicitBias/M3e/Smooth.lean`), so
  the loss never exceeds its starting value `K`;
* as in M3c.5, `R_{t+1} ≤ R_t - c R_t²` with `c = η (1 - η/8) γ² / (1 + n K)²`, so `R_t → 0`;
* hence `η R_T ≤ 1` for some `T`. The iterates from step `T` on are gradient descent started
  at `w_T`, so `ImplicitBias/M3e/Small.lean` gives the direction of `t ↦ w_{t+T}`, which is
  the direction of `t ↦ w_t`.

The norm bound is then removed by the rescaling of `ImplicitBias/M3d/`, which turns
`‖z i‖ ≤ B` and step `η` into norm at most `1` and step `η B²`.
-/
import ImplicitBias.Spec.M3e
import ImplicitBias.M3e.Smooth
import ImplicitBias.M3e.Small
import ImplicitBias.M3d.LogisticScaling

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### Gradient descent restarted -/

/-- The iterates from step `T` on are gradient descent started at the `T`-th iterate. -/
theorem gdLogisticFrom_add (z : Fin n → V) (η : ℝ) (w₀ : V) (T t : ℕ) :
    gdLogisticFrom z η w₀ (T + t) = gdLogisticFrom z η (gdLogisticFrom z η w₀ T) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show gdLogisticFrom z η w₀ (T + t + 1)
      = gdLogisticFrom z η (gdLogisticFrom z η w₀ T) (t + 1)
    rw [gdLogisticFrom_succ, gdLogisticFrom_succ, ih]

theorem gdLogisticFrom_add' (z : Fin n → V) (η : ℝ) (w₀ : V) (T t : ℕ) :
    gdLogisticFrom z η (gdLogisticFrom z η w₀ T) t = gdLogisticFrom z η w₀ (t + T) := by
  rw [Nat.add_comm t T, gdLogisticFrom_add]

/-! ### Data of norm at most `1`, `0 < η < 8` -/

/-- The loss never exceeds its starting value. -/
theorem logisticLoss_gdLogisticFrom_le_wide [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη8 : η < 8) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ t) ≤ logisticLoss z w₀ := by
  have ha : 0 ≤ η * (1 - η / 8) := mul_nonneg hη.le (by linarith)
  induction t with
  | zero => exact le_of_eq (by rw [gdLogisticFrom_zero])
  | succ t ih =>
    have h := logisticLoss_step_le_wide z hz hη (gdLogisticFrom z η w₀ t)
    rw [← gdLogisticFrom_succ] at h
    have hp : 0 ≤ η * (1 - η / 8) * ‖gradLogisticLoss z (gdLogisticFrom z η w₀ t)‖ ^ 2 :=
      mul_nonneg ha (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - c R_t²` with
`c = η (1 - η/8) γ² / (1 + n R_0)²`. -/
theorem logisticLoss_gdLogisticFrom_succ_le_wide [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη8 : η < 8) (w₀ : V) (t : ℕ) :
    logisticLoss z (gdLogisticFrom z η w₀ (t + 1))
      ≤ logisticLoss z (gdLogisticFrom z η w₀ t)
        - η * (1 - η / 8) * margin z u₀ ^ 2 * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2
          * logisticLoss z (gdLogisticFrom z η w₀ t) ^ 2 := by
  have ha : 0 ≤ η * (1 - η / 8) := mul_nonneg hη.le (by linarith)
  have h := logisticLoss_step_le_wide z hz hη (gdLogisticFrom z η w₀ t)
  rw [← gdLogisticFrom_succ] at h
  have hB := margin_mul_avgSigm_le_norm z hu₀ (gdLogisticFrom z η w₀ t)
  have hR0 := (logisticLoss_pos z (gdLogisticFrom z η w₀ t)).le
  have hQ0 := (avgSigm_pos z (gdLogisticFrom z η w₀ t)).le
  have hRQ := logisticLoss_le_mul_avgSigm_of_le z (gdLogisticFrom z η w₀ t)
    (logisticLoss_gdLogisticFrom_le_wide z hz hη hη8 w₀ t)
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
  have haγ : 0 ≤ η * (1 - η / 8) * margin z u₀ ^ 2 := mul_nonneg ha (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hsqQ haγ, mul_le_mul_of_nonneg_left hsqG ha]

/-- **The loss tends to zero** for `0 < η < 8`. -/
theorem tendsto_logisticLoss_gdLogisticFrom_wide [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη8 : η < 8) (w₀ : V) :
    Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0) := by
  have hNK : 0 < 1 + (n : ℝ) * logisticLoss z w₀ := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have := mul_nonneg hn0 (logisticLoss_pos z w₀).le
    linarith
  have ha : 0 < η * (1 - η / 8) := mul_pos hη (by linarith)
  have hc : 0 < η * (1 - η / 8) * margin z u₀ ^ 2
      * ((1 + (n : ℝ) * logisticLoss z w₀)⁻¹) ^ 2 :=
    mul_pos (mul_pos ha (pow_pos hγ 2)) (pow_pos (inv_pos.mpr hNK) 2)
  exact tendsto_zero_of_sub_sq (R := fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) hc
    (fun t => logisticLoss_pos z (gdLogisticFrom z η w₀ t))
    (fun t => logisticLoss_gdLogisticFrom_succ_le_wide z hz hu₀ hγ hη hη8 w₀ t)

/-- **The direction converges** for `0 < η < 8`: after finitely many steps the loss is small
enough for `tendsto_direction_gdLogisticFrom_of_small`. -/
theorem tendsto_direction_gdLogisticFrom_wide [NeZero n] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) (hη8 : η < 8) (w₀ : V) :
    (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
      Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
        atTop (𝓝 u₀) := by
  have hloss := Metric.tendsto_atTop.mp
    (tendsto_logisticLoss_gdLogisticFrom_wide z hz hu₀ hγ hη hη8 w₀)
  obtain ⟨T, hT⟩ := hloss η⁻¹ (inv_pos.mpr hη)
  have h1 := hT T (le_refl T)
  rw [Real.dist_eq, sub_zero] at h1
  have h2 : logisticLoss z (gdLogisticFrom z η w₀ T) < η⁻¹ :=
    lt_of_le_of_lt (le_abs_self _) h1
  have h0 : η * logisticLoss z (gdLogisticFrom z η w₀ T) ≤ 1 := by
    have h3 := mul_lt_mul_of_pos_left h2 hη
    rw [mul_inv_cancel₀ hη.ne'] at h3
    exact h3.le
  have hsmall := tendsto_direction_gdLogisticFrom_of_small z hz hu₀ hγ hη h0
  simp only [gdLogisticFrom_add' z η w₀ T] at hsmall
  obtain ⟨⟨T', hT'⟩, hdir⟩ := hsmall
  refine ⟨⟨T' + T, fun t ht => ?_⟩, ?_⟩
  · have hle : T ≤ t := by omega
    have h4 := hT' (t - T) (by omega)
    rwa [Nat.sub_add_cancel hle] at h4
  · exact (tendsto_add_atTop_iff_nat
      (f := fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t) T).mp hdir

/-! ### The statements -/

/-- **M3e.0 is proved.** -/
theorem m3e_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3e_0 z :=
  fun B hz hsep w₀ η hη h0 => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have hsep' := separable_inv_smul z hB hsep
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir (fun i => B⁻¹ • z i) hsep'
    have h := tendsto_logisticLoss_gdLogisticFrom_of_small (fun i => B⁻¹ • z i)
      (fun i => norm_inv_smul_le_one hB (hz i)) hu₀ hγ (η := η * B ^ 2) (w₀ := B • w₀)
      (mul_pos hη (pow_pos hB 2)) (by rw [logisticLoss_inv_smul z hB.ne']; exact h0)
    simp only [gdLogisticFrom_inv_smul z hB.ne', logisticLoss_inv_smul z hB.ne'] at h
    exact h

/-- **M3e.1 is proved.** -/
theorem m3e_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3e_1 z :=
  fun B hz hsep w₀ η hη h0 u₀ hu₀ => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have hsep' := separable_inv_smul z hB hsep
    have hu₀' := isMaxMarginDir_inv_smul z hB hu₀
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir (fun i => B⁻¹ • z i) hsep'
    have hγ : 0 < margin (fun i => B⁻¹ • z i) u₀ :=
      lt_of_lt_of_le hγ₁ (hu₀'.2 u₁ (le_of_eq hu₁.1))
    have h := tendsto_direction_gdLogisticFrom_of_small (fun i => B⁻¹ • z i)
      (fun i => norm_inv_smul_le_one hB (hz i)) hu₀' hγ (η := η * B ^ 2) (w₀ := B • w₀)
      (mul_pos hη (pow_pos hB 2)) (by rw [logisticLoss_inv_smul z hB.ne']; exact h0)
    simp only [gdLogisticFrom_inv_smul z hB.ne', inv_norm_smul_smul hB] at h
    obtain ⟨⟨T, hT⟩, hdir⟩ := h
    exact ⟨⟨T, fun t ht h0' => hT t ht (by rw [h0', smul_zero])⟩, hdir⟩

/-- **M3e.2 is proved.** -/
theorem m3e_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3e_2 z :=
  fun B hz hsep w₀ η hη h8 => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have hsep' := separable_inv_smul z hB hsep
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir (fun i => B⁻¹ • z i) hsep'
    have h := tendsto_logisticLoss_gdLogisticFrom_wide (fun i => B⁻¹ • z i)
      (fun i => norm_inv_smul_le_one hB (hz i)) hu₀ hγ (η := η * B ^ 2)
      (mul_pos hη (pow_pos hB 2)) h8 (B • w₀)
    simp only [gdLogisticFrom_inv_smul z hB.ne', logisticLoss_inv_smul z hB.ne'] at h
    exact h

/-- **M3e.3 is proved.** -/
theorem m3e_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3e_3 z :=
  fun B hz hsep w₀ η hη h8 u₀ hu₀ => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have hsep' := separable_inv_smul z hB hsep
    have hu₀' := isMaxMarginDir_inv_smul z hB hu₀
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir (fun i => B⁻¹ • z i) hsep'
    have hγ : 0 < margin (fun i => B⁻¹ • z i) u₀ :=
      lt_of_lt_of_le hγ₁ (hu₀'.2 u₁ (le_of_eq hu₁.1))
    have h := tendsto_direction_gdLogisticFrom_wide (fun i => B⁻¹ • z i)
      (fun i => norm_inv_smul_le_one hB (hz i)) hu₀' hγ (η := η * B ^ 2)
      (mul_pos hη (pow_pos hB 2)) h8 (B • w₀)
    simp only [gdLogisticFrom_inv_smul z hB.ne', inv_norm_smul_smul hB] at h
    obtain ⟨⟨T, hT⟩, hdir⟩ := h
    exact ⟨⟨T, fun t ht h0' => hT t ht (by rw [h0', smul_zero])⟩, hdir⟩

end ImplicitBias
