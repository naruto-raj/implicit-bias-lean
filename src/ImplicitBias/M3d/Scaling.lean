/-
# M3d proofs, part 1: rescaling, and the exponential loss on data of any size (M3d.0, M3d.1)

Let `c > 0`. Replace the data `z i` by `c⁻¹ • z i` and the weights `w` by `c • w`. Then

* `⟪c • w, c⁻¹ • z i⟫ = ⟪w, z i⟫`, so both losses are unchanged;
* both gradients are multiplied by `c⁻¹`;
* `c •` (gradient descent on `z` with step `η` from `w₀`) is gradient descent on the rescaled
  data with step `η c²` from `c • w₀`;
* the margin is multiplied by `c⁻¹`, so the max-margin direction and separability are
  unchanged;
* `c • w` and `w` have the same direction.

With `c = B`, where `‖z i‖ ≤ B`, the rescaled data have norm at most `1`, and M3c.3, M3c.4
give M3d.0, M3d.1. `B > 0` is automatic: separable data contain a nonzero point, so there is
no separate case `B = 0`. The logistic loss is in `ImplicitBias/M3d/LogisticScaling.lean`.
-/
import ImplicitBias.Spec.M3d
import ImplicitBias.M3c.ExpFrom

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### Rescaling: inner products, sums, directions -/

theorem inner_smul_inv_smul {c : ℝ} (hc : c ≠ 0) (w x : V) :
    inner ℝ (c • w) (c⁻¹ • x) = inner ℝ w x := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem smul_sum_smul_inv_smul (c a : ℝ) (f : Fin n → ℝ) (z : Fin n → V) :
    a • ∑ i, f i • c⁻¹ • z i = c⁻¹ • a • ∑ i, f i • z i := by
  have h1 : ∑ i, f i • c⁻¹ • z i = ∑ i, c⁻¹ • f i • z i :=
    Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [h1, ← Finset.smul_sum, smul_comm]

/-- `c • w` and `w` have the same direction when `c > 0`. -/
theorem inv_norm_smul_smul {c : ℝ} (hc : 0 < c) (w : V) :
    (‖c • w‖)⁻¹ • c • w = (‖w‖)⁻¹ • w := by
  have e : c⁻¹ * ‖w‖⁻¹ * c = ‖w‖⁻¹ := by
    rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul, e]

/-- On separable data, a bound on the norms of the data is positive. -/
theorem pos_of_separable_of_norm_le [NeZero n] (z : Fin n → V) {B : ℝ}
    (hz : ∀ i, ‖z i‖ ≤ B) (hsep : Separable z) : 0 < B := by
  obtain ⟨u, hu⟩ := hsep
  have hne : z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ ≠ 0 := by
    intro h
    have h1 := hu ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rw [h, inner_zero_right] at h1
    exact lt_irrefl _ h1
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (hz _)

theorem norm_inv_smul_le_one {B : ℝ} (hB : 0 < B) {x : V} (hx : ‖x‖ ≤ B) :
    ‖B⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hB]
  have h := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hB).le
  rwa [inv_mul_cancel₀ hB.ne'] at h

/-! ### Rescaling: margin, max-margin direction, separability -/

theorem margin_inv_smul [NeZero n] (z : Fin n → V) {c : ℝ} (hc : 0 < c) (u : V) :
    margin (fun i => c⁻¹ • z i) u = c⁻¹ * margin z u := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  apply le_antisymm
  · have h : c * margin (fun i => c⁻¹ • z i) u ≤ margin z u := by
      rw [le_margin_iff]
      intro i
      have h1 : margin (fun i => c⁻¹ • z i) u ≤ -inner ℝ u (c⁻¹ • z i) :=
        margin_le (fun i => c⁻¹ • z i) u i
      rw [real_inner_smul_right] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      have e2 : c * -(c⁻¹ * inner ℝ u (z i)) = -inner ℝ u (z i) := by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      rw [e2] at h2
      exact h2
    have h2 := mul_le_mul_of_nonneg_left h hci.le
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  · rw [le_margin_iff]
    intro i
    have h1 := mul_le_mul_of_nonneg_left (margin_le z u i) hci.le
    show c⁻¹ * margin z u ≤ -inner ℝ u (c⁻¹ • z i)
    rw [real_inner_smul_right, ← mul_neg]
    exact h1

theorem isMaxMarginDir_inv_smul [NeZero n] (z : Fin n → V) {c : ℝ} (hc : 0 < c) {u₀ : V}
    (h : IsMaxMarginDir z u₀) : IsMaxMarginDir (fun i => c⁻¹ • z i) u₀ := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [margin_inv_smul z hc u, margin_inv_smul z hc u₀]
  exact mul_le_mul_of_nonneg_left (h.2 u hu) (inv_pos.mpr hc).le

theorem separable_inv_smul (z : Fin n → V) {c : ℝ} (hc : 0 < c) (h : Separable z) :
    Separable (fun i => c⁻¹ • z i) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, fun i => ?_⟩
  show inner ℝ u (c⁻¹ • z i) < 0
  rw [real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hc) (hu i)

/-! ### Rescaling: the exponential loss -/

theorem expLoss_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (w : V) :
    expLoss (fun i => c⁻¹ • z i) (c • w) = expLoss z w := by
  have h : ∀ i, inner ℝ (c • w) (c⁻¹ • z i) = inner ℝ w (z i) :=
    fun i => inner_smul_inv_smul hc w (z i)
  show (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ (c • w) (c⁻¹ • z i))
    = (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ w (z i))
  simp only [h]

theorem gradExpLoss_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (w : V) :
    gradExpLoss (fun i => c⁻¹ • z i) (c • w) = c⁻¹ • gradExpLoss z w := by
  have h : ∀ i, inner ℝ (c • w) (c⁻¹ • z i) = inner ℝ w (z i) :=
    fun i => inner_smul_inv_smul hc w (z i)
  show (n : ℝ)⁻¹ • ∑ i, Real.exp (inner ℝ (c • w) (c⁻¹ • z i)) • c⁻¹ • z i
    = c⁻¹ • (n : ℝ)⁻¹ • ∑ i, Real.exp (inner ℝ w (z i)) • z i
  simp only [h]
  exact smul_sum_smul_inv_smul c _ (fun i => Real.exp (inner ℝ w (z i))) z

theorem gdExpFrom_inv_smul (z : Fin n → V) {c : ℝ} (hc : c ≠ 0) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdExpFrom (fun i => c⁻¹ • z i) (η * c ^ 2) (c • w₀) t = c • gdExpFrom z η w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : η * c ^ 2 * c⁻¹ = c * η := by
      have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
      linear_combination (η * c) * h1
    rw [gdExpFrom_succ, gdExpFrom_succ, ih, gradExpLoss_inv_smul z hc, smul_sub, smul_smul,
      smul_smul, e]

/-! ### The statements -/

/-- **M3d.0 is proved.** -/
theorem m3d_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3d_0 z :=
  fun B hz hsep w₀ η hη h0 => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have h := m3c_3 (fun i => B⁻¹ • z i) (fun i => norm_inv_smul_le_one hB (hz i))
      (separable_inv_smul z hB hsep) (B • w₀) (η * B ^ 2) (mul_pos hη (pow_pos hB 2))
      (by rw [expLoss_inv_smul z hB.ne']; exact h0)
    simp only [gdExpFrom_inv_smul z hB.ne', expLoss_inv_smul z hB.ne'] at h
    exact h

/-- **M3d.1 is proved.** -/
theorem m3d_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3d_1 z :=
  fun B hz hsep w₀ η hη h0 u₀ hu₀ => by
    have hB := pos_of_separable_of_norm_le z hz hsep
    have h := m3c_4 (fun i => B⁻¹ • z i) (fun i => norm_inv_smul_le_one hB (hz i))
      (separable_inv_smul z hB hsep) (B • w₀) (η * B ^ 2) (mul_pos hη (pow_pos hB 2))
      (by rw [expLoss_inv_smul z hB.ne']; exact h0) u₀ (isMaxMarginDir_inv_smul z hB hu₀)
    simp only [gdExpFrom_inv_smul z hB.ne', inv_norm_smul_smul hB] at h
    obtain ⟨⟨T, hT⟩, hdir⟩ := h
    exact ⟨⟨T, fun t ht h0' => hT t ht (by rw [h0', smul_zero])⟩, hdir⟩

end ImplicitBias
