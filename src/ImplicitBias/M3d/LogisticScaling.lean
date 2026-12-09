/-
# M3d proofs, part 2: the logistic loss on data of any size (M3d.2, M3d.3)

The rescaling of `ImplicitBias/M3d/Scaling.lean` applied to the logistic loss: the loss is
unchanged, the gradient is multiplied by `c⁻¹`, and `c •` (gradient descent on `z` with step
`η` from `w₀`) is gradient descent on the rescaled data with step `η c²` from `c • w₀`.
With `c = B`, M3c.5 and M3c.6 give M3d.2 and M3d.3.
-/
import ImplicitBias.M3d.Scaling
import ImplicitBias.M3c.LogisticFrom

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### Rescaling: the logistic loss -/

theorem logisticLoss_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (w : V) :
    logisticLoss (fun i => c⁻¹ • z i) (c • w) = logisticLoss z w := by
  have h : ∀ i, inner ℝ (c • w) (c⁻¹ • z i) = inner ℝ w (z i) :=
    fun i => inner_smul_inv_smul hc w (z i)
  show (n : ℝ)⁻¹ * ∑ i, Real.log (1 + Real.exp (inner ℝ (c • w) (c⁻¹ • z i)))
    = (n : ℝ)⁻¹ * ∑ i, Real.log (1 + Real.exp (inner ℝ w (z i)))
  simp only [h]

theorem gradLogisticLoss_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (w : V) :
    gradLogisticLoss (fun i => c⁻¹ • z i) (c • w) = c⁻¹ • gradLogisticLoss z w := by
  have h : ∀ i, inner ℝ (c • w) (c⁻¹ • z i) = inner ℝ w (z i) :=
    fun i => inner_smul_inv_smul hc w (z i)
  show (n : ℝ)⁻¹ • ∑ i, (Real.exp (inner ℝ (c • w) (c⁻¹ • z i))
        / (1 + Real.exp (inner ℝ (c • w) (c⁻¹ • z i)))) • c⁻¹ • z i
    = c⁻¹ • (n : ℝ)⁻¹ • ∑ i, (Real.exp (inner ℝ w (z i))
        / (1 + Real.exp (inner ℝ w (z i)))) • z i
  simp only [h]
  exact smul_sum_smul_inv_smul c _
    (fun i => Real.exp (inner ℝ w (z i)) / (1 + Real.exp (inner ℝ w (z i)))) z

theorem gdLogisticFrom_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (η : ℝ) (w₀ : V)
    (t : ℕ) :
    gdLogisticFrom (fun i => c⁻¹ • z i) (η * c ^ 2) (c • w₀) t
      = c • gdLogisticFrom z η w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : η * c ^ 2 * c⁻¹ = c * η := by
      have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      linear_combination (η * c) * h1
    rw [gdLogisticFrom_succ, gdLogisticFrom_succ, ih, gradLogisticLoss_inv_smul z hc,
      smul_sub, smul_smul, smul_smul, e]

/-! ### The statements -/

/-- **M3d.2 is proved.** -/
theorem m3d_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3d_2 z :=
  fun B hz hsep w₀ η hη h0 => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have h := m3c_5 (fun i => B⁻¹ • z i) (fun i => norm_inv_smul_le_one hB (hz i))
      (separable_inv_smul z hB hsep) (B • w₀) (η * B ^ 2) (mul_pos hη (pow_pos hB 2)) h0
    simp only [gdLogisticFrom_inv_smul z hB.ne', logisticLoss_inv_smul z hB.ne'] at h
    exact h

/-- **M3d.3 is proved.** -/
theorem m3d_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3d_3 z :=
  fun B hz hsep w₀ η hη h0 u₀ hu₀ => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have h := m3c_6 (fun i => B⁻¹ • z i) (fun i => norm_inv_smul_le_one hB (hz i))
      (separable_inv_smul z hB hsep) (B • w₀) (η * B ^ 2) (mul_pos hη (pow_pos hB 2)) h0
      u₀ (isMaxMarginDir_inv_smul z hB hu₀)
    simp only [gdLogisticFrom_inv_smul z hB.ne', inv_norm_smul_smul hB] at h
    obtain ⟨⟨T, hT⟩, hdir⟩ := h
    exact ⟨⟨T, fun t ht h0' => hT t ht (by rw [h0', smul_zero])⟩, hdir⟩

end ImplicitBias
