/-
# M3c and M3d: the theorems apply to concrete data (non-vacuity witnesses)

The data are the two samples of `ImplicitBias/M3a/NonVacuity.lean`,

    z 0 = (-1, 0),    z 1 = (0, -1).

**M3c, from a nonzero starting point.** Take `w₀ = (1, 1) ≠ 0` and `η = 1`. Then
`⟪w₀, z i⟫ = -1 < 0`, so the exponential loss at `w₀` is at most `1` and the step condition
`η · R(w₀) ≤ 1` of M3c.3 and M3c.4 holds; for the logistic loss `η ≤ 1` is all that is needed.
The proved theorems are applied to this instance.

**M3d, with a bound other than `1`.** Take the data `z2 i = 2 • z i`, so `‖z2 i‖ ≤ 2`, with
`B = 2` and `η = 1/4`, so that `η B² = 1`. The proved theorems are applied to this instance.
-/
import ImplicitBias.M3a.NonVacuity
import ImplicitBias.M3d.LogisticScaling

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- If `⟪w, z i⟫ ≤ 0` for every sample then the exponential loss at `w` is at most `1`. -/
theorem expLoss_le_one_of_inner_nonpos [NeZero n] (z : Fin n → V) (w : V)
    (h : ∀ i, inner ℝ w (z i) ≤ 0) : expLoss z w ≤ 1 := by
  show (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ w (z i)) ≤ 1
  refine inv_mul_sum_le_one (fun i => Real.exp (inner ℝ w (z i))) fun i => ?_
  show Real.exp (inner ℝ w (z i)) ≤ 1
  have h1 := Real.exp_le_exp.mpr (h i)
  rwa [Real.exp_zero] at h1

end ImplicitBias

namespace ImplicitBias.NonVacuityM3d

open ImplicitBias.NonVacuityM3a

/-- The starting point `w₀ = (1, 1)`. -/
noncomputable def w₀ : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

theorem inner_w₀_z (i : Fin 2) : inner ℝ w₀ (z i) < 0 := by
  show inner ℝ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
    (-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) < 0
  rw [inner_neg_right, EuclideanSpace.inner_single_right]
  fin_cases i <;> simp

/-- The starting point is not zero. -/
theorem w₀_ne_zero : w₀ ≠ 0 := by
  intro h
  have h1 := inner_w₀_z 0
  rw [h, inner_zero_left] at h1
  exact lt_irrefl _ h1

theorem expLoss_w₀_le_one : expLoss z w₀ ≤ 1 :=
  expLoss_le_one_of_inner_nonpos z w₀ fun i => (inner_w₀_z i).le

/-! ### M3c from the nonzero starting point `w₀`, with `η = 1` -/

/-- The hypotheses of M3c.3 to M3c.6 hold for `z`, `w₀ ≠ 0` and `η = 1`. -/
theorem m3c_hypotheses_satisfiable :
    (∀ i, ‖z i‖ ≤ 1) ∧ Separable z ∧ w₀ ≠ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1
      ∧ (1 : ℝ) * expLoss z w₀ ≤ 1 :=
  ⟨norm_z_le, separable_z, w₀_ne_zero, one_pos, le_refl 1, by
    rw [one_mul]
    exact expLoss_w₀_le_one⟩

/-- **M3c.3 on the example.** -/
theorem exp_loss_tendsto_zero :
    Tendsto (fun t => expLoss z (gdExpFrom z (1 : ℝ) w₀ t)) atTop (𝓝 0) :=
  m3c_3 z norm_z_le separable_z w₀ (1 : ℝ) one_pos m3c_hypotheses_satisfiable.2.2.2.2.2

/-- **M3c.4 on the example.** -/
theorem exp_direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z u₀ ∧
      (∃ T : ℕ, ∀ t, T ≤ t → gdExpFrom z (1 : ℝ) w₀ t ≠ 0) ∧
        Tendsto (fun t => (‖gdExpFrom z (1 : ℝ) w₀ t‖)⁻¹ • gdExpFrom z (1 : ℝ) w₀ t) atTop
          (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  have h := m3c_4 z norm_z_le separable_z w₀ (1 : ℝ) one_pos
    m3c_hypotheses_satisfiable.2.2.2.2.2 u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

/-- **M3c.5 on the example.** -/
theorem logistic_loss_tendsto_zero :
    Tendsto (fun t => logisticLoss z (gdLogisticFrom z (1 : ℝ) w₀ t)) atTop (𝓝 0) :=
  m3c_5 z norm_z_le separable_z w₀ (1 : ℝ) one_pos (le_refl 1)

/-- **M3c.6 on the example.** -/
theorem logistic_direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z u₀ ∧
      (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z (1 : ℝ) w₀ t ≠ 0) ∧
        Tendsto (fun t => (‖gdLogisticFrom z (1 : ℝ) w₀ t‖)⁻¹ • gdLogisticFrom z (1 : ℝ) w₀ t)
          atTop (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  have h := m3c_6 z norm_z_le separable_z w₀ (1 : ℝ) one_pos (le_refl 1) u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

/-! ### M3d with `B = 2`: the data `2 • z`, from `w₀`, with `η = 1/4` -/

/-- The samples scaled by two: `z2 0 = (-2, 0)`, `z2 1 = (0, -2)`. -/
noncomputable def z2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => (2 : ℝ) • z i

theorem norm_z2_le (i : Fin 2) : ‖z2 i‖ ≤ 2 := by
  show ‖(2 : ℝ) • z i‖ ≤ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := norm_z_le i
  linarith

theorem inner_w₀_z2 (i : Fin 2) : inner ℝ w₀ (z2 i) < 0 := by
  show inner ℝ w₀ ((2 : ℝ) • z i) < 0
  rw [real_inner_smul_right]
  have h := inner_w₀_z i
  linarith

theorem separable_z2 : Separable z2 := ⟨w₀, inner_w₀_z2⟩

theorem expLoss_z2_w₀_le_one : expLoss z2 w₀ ≤ 1 :=
  expLoss_le_one_of_inner_nonpos z2 w₀ fun i => (inner_w₀_z2 i).le

/-- The hypotheses of M3d.0 to M3d.3 hold for `z2`, `B = 2`, `w₀` and `η = 1/4`. -/
theorem m3d_hypotheses_satisfiable :
    (∀ i, ‖z2 i‖ ≤ 2) ∧ Separable z2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) * 2 ^ 2 ≤ 1
      ∧ (1 / 4 : ℝ) * 2 ^ 2 * expLoss z2 w₀ ≤ 1 :=
  ⟨norm_z2_le, separable_z2, by norm_num, by norm_num, by
    have e : (1 / 4 : ℝ) * 2 ^ 2 = 1 := by norm_num
    rw [e, one_mul]
    exact expLoss_z2_w₀_le_one⟩

/-- **M3d.0 on the example.** -/
theorem scaled_exp_loss_tendsto_zero :
    Tendsto (fun t => expLoss z2 (gdExpFrom z2 (1 / 4 : ℝ) w₀ t)) atTop (𝓝 0) :=
  m3d_0 z2 2 norm_z2_le separable_z2 w₀ (1 / 4 : ℝ) m3d_hypotheses_satisfiable.2.2.1
    m3d_hypotheses_satisfiable.2.2.2.2

/-- **M3d.2 on the example.** -/
theorem scaled_logistic_loss_tendsto_zero :
    Tendsto (fun t => logisticLoss z2 (gdLogisticFrom z2 (1 / 4 : ℝ) w₀ t)) atTop (𝓝 0) :=
  m3d_2 z2 2 norm_z2_le separable_z2 w₀ (1 / 4 : ℝ) m3d_hypotheses_satisfiable.2.2.1
    m3d_hypotheses_satisfiable.2.2.2.1

/-- **M3d.3 on the example.** -/
theorem scaled_logistic_direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z2 u₀ ∧
      (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z2 (1 / 4 : ℝ) w₀ t ≠ 0) ∧
        Tendsto (fun t => (‖gdLogisticFrom z2 (1 / 4 : ℝ) w₀ t‖)⁻¹
            • gdLogisticFrom z2 (1 / 4 : ℝ) w₀ t) atTop (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z2 separable_z2
  have h := m3d_3 z2 2 norm_z2_le separable_z2 w₀ (1 / 4 : ℝ)
    m3d_hypotheses_satisfiable.2.2.1 m3d_hypotheses_satisfiable.2.2.2.1 u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

end ImplicitBias.NonVacuityM3d
