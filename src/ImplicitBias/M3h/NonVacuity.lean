/-
# M3h: the theorems apply to a smooth loss that is not the logistic loss (non-vacuity witness)

The loss is `ψ s = log (1 + exp (s - 1)) + log (1 + exp s)`: a shifted softplus plus the
logistic loss, with derivative `ψ' s = exp (s - 1) / (1 + exp (s - 1)) + exp s / (1 + exp s)`.

* The shifted softplus is in the class with constants `(1/2 · exp (-1), 1, 1)`
  (`IsTailLoss.shift` applied to M3g.3), so by M3g.4 `ψ` is in the class with
  `a = 1/2 · exp (-1) + 1/2`, `c = max 1 1`, `K = max 1 1`.
* Each summand is smooth on the whole line with `β = 1/4` (M3h.2 and `smooth_shift`), so by
  M3h.3 `ψ` is smooth with `β = 1/4 + 1/4`.

The data are the two samples of `ImplicitBias/M3a/NonVacuity.lean`, the starting point is
`w₀ = 0` and `η = 1`, so `η β = 1/2 < 2`. M3h.0 and M3h.1 are applied to this instance.

M3g does not apply here with these constants: at `w₀ = 0` every sample has loss
`ψ 0 ≥ log 2 ≥ 1/2`, so `2 c n R(w₀) ≥ 2 > 1` and the start condition of M3g.0 fails
(`m3g_start_condition_fails`).
-/
import ImplicitBias.M3a.NonVacuity
import ImplicitBias.M3g.Logistic
import ImplicitBias.M3h.Smooth
import ImplicitBias.M3h.Direction
import ImplicitBias.M3h.Shift

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- If every sample has loss at least `b`, so does the average. -/
theorem le_genLoss_of_forall_le [NeZero n] (ψ : ℝ → ℝ) (z : Fin n → V) (w : V) {b : ℝ}
    (hb : ∀ i, b ≤ ψ (inner ℝ w (z i))) : b ≤ genLoss ψ z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hb i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold genLoss
  calc b = (n : ℝ)⁻¹ * ((n : ℝ) * b) := (inv_mul_cancel_left₀ hn.ne' b).symm
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ψ (inner ℝ w (z i)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)

end ImplicitBias

namespace ImplicitBias.NonVacuityM3h

open ImplicitBias.NonVacuityM3a

/-- The loss `ψ s = log (1 + exp (s - 1)) + log (1 + exp s)`. -/
noncomputable def psi : ℝ → ℝ :=
  fun s => Real.log (1 + Real.exp (s - 1)) + Real.log (1 + Real.exp s)

/-- Its derivative. -/
noncomputable def psi' : ℝ → ℝ :=
  fun s => Real.exp (s - 1) / (1 + Real.exp (s - 1)) + Real.exp s / (1 + Real.exp s)

/-- The shifted softplus is in the class. -/
theorem shifted_isTailLoss :
    IsTailLoss (fun s => Real.log (1 + Real.exp (s - 1)))
      (fun s => Real.exp (s - 1) / (1 + Real.exp (s - 1))) (1 / 2 * Real.exp (-1)) 1 1 :=
  (show IsTailLoss (fun s => Real.log (1 + Real.exp s))
      (fun s => Real.exp s / (1 + Real.exp s)) (1 / 2) 1 1 from m3g_3).shift
    (τ := 1) zero_le_one

/-- `ψ` is in the class: M3g.4 applied to the shifted softplus and to M3g.3. -/
theorem psi_isTailLoss :
    IsTailLoss psi psi' (1 / 2 * Real.exp (-1) + 1 / 2) (max 1 1) (max 1 1) :=
  m3g_4 (fun s => Real.log (1 + Real.exp (s - 1)))
    (fun s => Real.exp (s - 1) / (1 + Real.exp (s - 1)))
    (fun s => Real.log (1 + Real.exp s)) (fun s => Real.exp s / (1 + Real.exp s))
    (1 / 2 * Real.exp (-1)) 1 1 (1 / 2) 1 1 shifted_isTailLoss m3g_3

/-- The shifted softplus is smooth on the whole line with `β = 1/4`. -/
theorem shifted_smooth : ∀ s δ : ℝ, Real.log (1 + Real.exp (s + δ - 1))
    ≤ Real.log (1 + Real.exp (s - 1)) + Real.exp (s - 1) / (1 + Real.exp (s - 1)) * δ
      + 1 / 4 / 2 * δ ^ 2 :=
  smooth_shift (φ := fun s => Real.log (1 + Real.exp s))
    (φ' := fun s => Real.exp s / (1 + Real.exp s)) (β := 1 / 4) m3h_2 1

/-- `ψ` is smooth on the whole line with `β = 1/4 + 1/4`. -/
theorem psi_smooth :
    ∀ s δ : ℝ, psi (s + δ) ≤ psi s + psi' s * δ + (1 / 4 + 1 / 4) / 2 * δ ^ 2 :=
  m3h_3 (fun s => Real.log (1 + Real.exp (s - 1)))
    (fun s => Real.exp (s - 1) / (1 + Real.exp (s - 1)))
    (fun s => Real.log (1 + Real.exp s)) (fun s => Real.exp s / (1 + Real.exp s))
    (1 / 4) (1 / 4) shifted_smooth m3h_2

/-- The hypotheses of M3h.0 and M3h.1 hold for `ψ`, `z`, `w₀ = 0` and `η = 1`. -/
theorem m3h_hypotheses_satisfiable :
    IsTailLoss psi psi' (1 / 2 * Real.exp (-1) + 1 / 2) (max 1 1) (max 1 1)
      ∧ (0 : ℝ) ≤ 1 / 4 + 1 / 4
      ∧ (∀ s δ : ℝ, psi (s + δ) ≤ psi s + psi' s * δ + (1 / 4 + 1 / 4) / 2 * δ ^ 2)
      ∧ (∀ i, ‖z i‖ ≤ 1) ∧ Separable z ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * (1 / 4 + 1 / 4) < 2 :=
  ⟨psi_isTailLoss, by norm_num, psi_smooth, norm_z_le, separable_z, one_pos, by norm_num⟩

/-- **M3h.0 on the example**, from `w₀ = 0`. -/
theorem shifted_sum_loss_tendsto_zero :
    Tendsto (fun t => genLoss psi z (gdGenFrom psi' z (1 : ℝ) 0 t)) atTop (𝓝 0) :=
  m3h_0 z psi psi' (1 / 2 * Real.exp (-1) + 1 / 2) (max 1 1) (max 1 1) (1 / 4 + 1 / 4)
    psi_isTailLoss m3h_hypotheses_satisfiable.2.1 psi_smooth norm_z_le separable_z 0 (1 : ℝ)
    one_pos m3h_hypotheses_satisfiable.2.2.2.2.2.2

/-- **M3h.1 on the example**, from `w₀ = 0`. -/
theorem shifted_sum_loss_direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z u₀ ∧
      (∃ T : ℕ, ∀ t, T ≤ t → gdGenFrom psi' z (1 : ℝ) 0 t ≠ 0) ∧
        Tendsto (fun t => (‖gdGenFrom psi' z (1 : ℝ) 0 t‖)⁻¹ • gdGenFrom psi' z (1 : ℝ) 0 t)
          atTop (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  have h := m3h_1 z psi psi' (1 / 2 * Real.exp (-1) + 1 / 2) (max 1 1) (max 1 1)
    (1 / 4 + 1 / 4) psi_isTailLoss m3h_hypotheses_satisfiable.2.1 psi_smooth norm_z_le
    separable_z 0 (1 : ℝ) one_pos m3h_hypotheses_satisfiable.2.2.2.2.2.2 u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

/-! ### M3g does not apply at `w₀ = 0` -/

theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  have e : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [e] at h
  linarith

theorem half_le_psi_zero : (1 : ℝ) / 2 ≤ psi 0 := by
  show (1 : ℝ) / 2 ≤ Real.log (1 + Real.exp (0 - 1)) + Real.log (1 + Real.exp 0)
  have h1 : 0 ≤ Real.log (1 + Real.exp (0 - 1)) := (logi_pos (0 - 1)).le
  have h2 := half_le_log_two
  have e : (1 : ℝ) + Real.exp 0 = 2 := by
    rw [Real.exp_zero]
    norm_num
  rw [e]
  exact le_trans h2 (le_add_of_nonneg_left h1)

/-- At `w₀ = 0` the starting loss is at least `1/2`. -/
theorem half_le_genLoss_zero : (1 : ℝ) / 2 ≤ genLoss psi z 0 :=
  le_genLoss_of_forall_le psi z 0 fun i => by
    rw [inner_zero_left]
    exact half_le_psi_zero

/-- **The start condition of M3g.0 fails at `w₀ = 0`** for `ψ` with the constants above:
`2 c n R(w₀) > 1`. So M3g does not give the conclusions above; M3h does. -/
theorem m3g_start_condition_fails :
    1 < 2 * max (1 : ℝ) 1 * ((2 : ℕ) : ℝ) * genLoss psi z 0 := by
  have hR := half_le_genLoss_zero
  have e1 : max (1 : ℝ) 1 = 1 := max_self 1
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [e1, e2]
  linarith

end ImplicitBias.NonVacuityM3h
