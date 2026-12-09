/-
# M3g: the theorems apply to a loss that is neither `exp` nor logistic (non-vacuity witness)

The loss is the sum `ψ s = exp s + log (1 + exp s)`, with derivative
`ψ' s = exp s + exp s / (1 + exp s)`. By M3g.2, M3g.3 and M3g.4 it is in the class, with
constants `a = 1 + 1/2`, `c = max 0 1`, `K = max 1 1`.

The data are the two samples of `ImplicitBias/M3a/NonVacuity.lean`,

    z 0 = (-1, 0),    z 1 = (0, -1),

and the starting point is `w₁ = (7, 7)`, so `⟪w₁, z i⟫ = -7`. Since `exp 7 ≥ 8`, each sample
has loss `ψ (-7) ≤ 2 exp (-7) ≤ 1/4`, so `R(w₁) ≤ 1/4`. With `n = 2` and `η = 1` the three
conditions of M3g.0 hold: `2 c n R ≤ 1`, `2 η R ≤ 1`, `8 K η R ≤ 3`. The proved theorems are
applied to this instance.
-/
import ImplicitBias.M3d.NonVacuity
import ImplicitBias.M3g.Logistic
import ImplicitBias.M3g.Direction

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- If every sample has loss at most `b`, so does the average. -/
theorem genLoss_le_of_forall_le [NeZero n] (ψ : ℝ → ℝ) (z : Fin n → V) (w : V) {b : ℝ}
    (hb : ∀ i, ψ (inner ℝ w (z i)) ≤ b) : genLoss ψ z w ≤ b := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hb i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold genLoss
  calc (n : ℝ)⁻¹ * ∑ i, ψ (inner ℝ w (z i))
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = b := inv_mul_cancel_left₀ hn.ne' b

end ImplicitBias

namespace ImplicitBias.NonVacuityM3g

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3d

/-- The loss `ψ s = exp s + log (1 + exp s)`. -/
noncomputable def psi : ℝ → ℝ := fun s => Real.exp s + Real.log (1 + Real.exp s)

/-- Its derivative `ψ' s = exp s + exp s / (1 + exp s)`. -/
noncomputable def psi' : ℝ → ℝ := fun s => Real.exp s + Real.exp s / (1 + Real.exp s)

/-- `ψ` is in the class: M3g.4 applied to M3g.2 and M3g.3. -/
theorem psi_isTailLoss : IsTailLoss psi psi' (1 + 1 / 2) (max 0 1) (max 1 1) :=
  m3g_4 Real.exp Real.exp (fun s => Real.log (1 + Real.exp s))
    (fun s => Real.exp s / (1 + Real.exp s)) 1 0 1 (1 / 2) 1 1 m3g_2 m3g_3

theorem inner_w₀_z_eq (i : Fin 2) : inner ℝ w₀ (z i) = -1 := by
  show inner ℝ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
    (-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) = -1
  rw [inner_neg_right, EuclideanSpace.inner_single_right]
  fin_cases i <;> simp

/-- The starting point `w₁ = (7, 7)`. -/
noncomputable def w₁ : EuclideanSpace ℝ (Fin 2) := (7 : ℝ) • w₀

theorem inner_w₁_z (i : Fin 2) : inner ℝ w₁ (z i) = -7 := by
  show inner ℝ ((7 : ℝ) • w₀) (z i) = -7
  rw [real_inner_smul_left, inner_w₀_z_eq]
  norm_num

theorem exp_neg_seven_le : Real.exp (-7) ≤ 1 / 8 := by
  have h := Real.add_one_le_exp (7 : ℝ)
  have h8 : (8 : ℝ) ≤ Real.exp 7 := by linarith
  rw [Real.exp_neg]
  calc (Real.exp 7)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
    _ = 1 / 8 := by norm_num

theorem psi_neg_seven_le : psi (-7) ≤ 1 / 4 := by
  show Real.exp (-7) + Real.log (1 + Real.exp (-7)) ≤ 1 / 4
  have h1 := exp_neg_seven_le
  have h2 : Real.log (1 + Real.exp (-7)) ≤ Real.exp (-7) := logi_le_exp (-7)
  linarith

/-- The starting loss is at most `1/4`. -/
theorem genLoss_w₁_le : genLoss psi z w₁ ≤ 1 / 4 :=
  genLoss_le_of_forall_le psi z w₁ fun i => by
    rw [inner_w₁_z]
    exact psi_neg_seven_le

/-- The hypotheses of M3g.0 and M3g.1 hold for `ψ`, `z`, `w₁` and `η = 1`. -/
theorem m3g_hypotheses_satisfiable :
    IsTailLoss psi psi' (1 + 1 / 2) (max 0 1) (max 1 1) ∧ (∀ i, ‖z i‖ ≤ 1) ∧ Separable z
      ∧ (0 : ℝ) < 1
      ∧ 2 * max (0 : ℝ) 1 * ((2 : ℕ) : ℝ) * genLoss psi z w₁ ≤ 1
      ∧ 2 * (1 : ℝ) * genLoss psi z w₁ ≤ 1
      ∧ 8 * max (1 : ℝ) 1 * 1 * genLoss psi z w₁ ≤ 3 := by
  have hR := genLoss_w₁_le
  have e0 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
  have e1 : max (1 : ℝ) 1 = 1 := max_self 1
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  refine ⟨psi_isTailLoss, norm_z_le, separable_z, one_pos, ?_, ?_, ?_⟩
  · rw [e0, e2]
    linarith
  · linarith
  · rw [e1]
    linarith

/-- **M3g.0 on the example.** -/
theorem sum_loss_tendsto_zero :
    Tendsto (fun t => genLoss psi z (gdGenFrom psi' z (1 : ℝ) w₁ t)) atTop (𝓝 0) :=
  m3g_0 z psi psi' (1 + 1 / 2) (max 0 1) (max 1 1) psi_isTailLoss norm_z_le separable_z
    w₁ (1 : ℝ) one_pos m3g_hypotheses_satisfiable.2.2.2.2.1
    m3g_hypotheses_satisfiable.2.2.2.2.2.1 m3g_hypotheses_satisfiable.2.2.2.2.2.2

/-- **M3g.1 on the example.** -/
theorem sum_loss_direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z u₀ ∧
      (∃ T : ℕ, ∀ t, T ≤ t → gdGenFrom psi' z (1 : ℝ) w₁ t ≠ 0) ∧
        Tendsto (fun t => (‖gdGenFrom psi' z (1 : ℝ) w₁ t‖)⁻¹ • gdGenFrom psi' z (1 : ℝ) w₁ t)
          atTop (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  have h := m3g_1 z psi psi' (1 + 1 / 2) (max 0 1) (max 1 1) psi_isTailLoss norm_z_le
    separable_z w₁ (1 : ℝ) one_pos m3g_hypotheses_satisfiable.2.2.2.2.1
    m3g_hypotheses_satisfiable.2.2.2.2.2.1 m3g_hypotheses_satisfiable.2.2.2.2.2.2 u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

end ImplicitBias.NonVacuityM3g
