/-
# M3h proofs, part 2: the loss tends to zero from any starting point (M3h.0)

Fix a loss `φ` in the class with derivative `φ'`, and suppose
`φ (s + δ) ≤ φ s + φ' s δ + (β/2) δ²` for all `s`, `δ`, with `β ≥ 0`. Notation as in
`ImplicitBias/M3g/Descent.lean`; `κ = η (1 - η β / 2)`, positive when `η β < 2`.

* smoothness of the average: `R (w + v) ≤ R w + ⟪G w, v⟫ + (β/2) ‖v‖²`, for every `v`;
* one step: `R (w - η G) ≤ R - κ ‖G‖²`; so the loss never exceeds its starting value `R₀`;
* comparison without a small loss: if `R w ≤ R₀` then `R w ≤ (1 + c n R₀) Ḡ w`;
* hence `R_{t+1} ≤ R_t - κ γ² / (1 + c n R₀)² · R_t²`, and `R_t → 0`.
-/
import ImplicitBias.Spec.M3h
import ImplicitBias.M3g.Descent

open Filter Topology

namespace ImplicitBias

/-- From a descent step `R' ≤ R - κ g²`, `γ D ≤ g` and `R ≤ M D` to a descent in `R` alone. -/
theorem sub_sq_of_compare {R R' g D γ κ M : ℝ} (hγ : 0 < γ) (hκ : 0 ≤ κ) (hM : 0 < M)
    (hR : 0 ≤ R) (hstep : R' ≤ R - κ * g ^ 2) (hB : γ * D ≤ g) (hcomp : R ≤ M * D) :
    R' ≤ R - κ * γ ^ 2 / M ^ 2 * R ^ 2 := by
  have hx : γ * R ≤ M * g := by
    nlinarith [mul_le_mul_of_nonneg_left hcomp hγ.le, mul_le_mul_of_nonneg_left hB hM.le]
  have hsq : (γ * R) ^ 2 ≤ (M * g) ^ 2 := pow_le_pow_left₀ (mul_nonneg hγ.le hR) hx 2
  have hdiv : γ ^ 2 * R ^ 2 / M ^ 2 ≤ g ^ 2 := by
    rw [div_le_iff₀ (pow_pos hM 2)]
    nlinarith [hsq]
  have e : κ * γ ^ 2 / M ^ 2 * R ^ 2 = κ * (γ ^ 2 * R ^ 2 / M ^ 2) := by ring
  have hfin := mul_le_mul_of_nonneg_left hdiv hκ
  rw [e]
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K β : ℝ}

/-- Smoothness of the averaged loss: `R (w + v) ≤ R w + ⟪G w, v⟫ + (β/2) ‖v‖²`. -/
theorem genLoss_add_le_of_smooth [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w v : V) :
    genLoss φ z (w + v)
      ≤ genLoss φ z w + inner ℝ (gradGenLoss φ' z w) v + β / 2 * ‖v‖ ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ (w + v) (z i))
        ≤ φ (inner ℝ w (z i)) + inner ℝ (φ' (inner ℝ w (z i)) • z i) v
          + β / 2 * ‖v‖ ^ 2 := by
    intro i _
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have hs2 : (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := by
      calc (inner ℝ v (z i)) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hs := hsm (inner ℝ w (z i)) (inner ℝ v (z i))
    have hβ2 : 0 ≤ β / 2 := by linarith
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [hs, mul_le_mul_of_nonneg_left hs2 hβ2]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum hn0
  have e := inv_mul_cancel_left₀ hn.ne' (β / 2 * ‖v‖ ^ 2)
  unfold genLoss gradGenLoss
  rw [real_inner_smul_left, sum_inner]
  nlinarith [hm, e]

/-- **One step of gradient descent** for a smooth loss:
`R (w - η G w) ≤ R w - η (1 - η β / 2) ‖G w‖²`. -/
theorem genLoss_step_le_of_smooth [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) (w : V) :
    genLoss φ z (w - η • gradGenLoss φ' z w)
      ≤ genLoss φ z w - η * (1 - η * β / 2) * ‖gradGenLoss φ' z w‖ ^ 2 := by
  have e2 : ‖-(η • gradGenLoss φ' z w)‖ = η * ‖gradGenLoss φ' z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have e1 : inner ℝ (gradGenLoss φ' z w) (-(η • gradGenLoss φ' z w))
      = -(η * ‖gradGenLoss φ' z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs := genLoss_add_le_of_smooth hβ hsm z hz w (-(η • gradGenLoss φ' z w))
  rw [← sub_eq_add_neg w (η • gradGenLoss φ' z w), e1, e2] at hs
  nlinarith [hs]

/-- The loss along gradient descent never exceeds its starting value. -/
theorem genLoss_gdGenFrom_le_of_smooth [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) (hηβ : η * β < 2)
    (w₀ : V) (t : ℕ) :
    genLoss φ z (gdGenFrom φ' z η w₀ t) ≤ genLoss φ z w₀ := by
  induction t with
  | zero => exact le_of_eq (by rw [gdGenFrom_zero])
  | succ t ih =>
    have hstep := genLoss_step_le_of_smooth hβ hsm z hz hη (gdGenFrom φ' z η w₀ t)
    rw [← gdGenFrom_succ] at hstep
    have hκ : 0 ≤ η * (1 - η * β / 2) := mul_nonneg hη.le (by linarith)
    have hp := mul_nonneg hκ (sq_nonneg ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖)
    linarith

/-- **Comparison without a small loss.** If `R w ≤ R₀` then `R w ≤ (1 + c n R₀) Ḡ w`. -/
theorem genLoss_le_mul_deriv [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    {R₀ : ℝ} (hR : genLoss φ z w ≤ R₀) :
    genLoss φ z w ≤ (1 + c * ((n : ℝ) * R₀)) * genLoss φ' z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ w (z i)) ≤ (1 + c * ((n : ℝ) * R₀)) * φ' (inner ℝ w (z i)) := by
    intro i _
    have t := (abs_le.mp (h.tail (inner ℝ w (z i)))).2
    have hle := le_natCast_mul_genLoss h z w i
    have hnR := mul_le_mul_of_nonneg_left hR hn.le
    have hφ : φ (inner ℝ w (z i)) ≤ (n : ℝ) * R₀ := le_trans hle hnR
    have p := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hφ (h.deriv_pos (inner ℝ w (z i))).le) h.c_nonneg
    nlinarith [t, p]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  unfold genLoss
  nlinarith [mul_le_mul_of_nonneg_left hsum hn0]

/-- **Descent in terms of the loss alone**, from any starting point. -/
theorem genLoss_gdGenFrom_succ_le_of_smooth [NeZero n] (h : IsTailLoss φ φ' a c K)
    (hβ : 0 ≤ β) (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hηβ : η * β < 2) (w₀ : V) (t : ℕ) :
    genLoss φ z (gdGenFrom φ' z η w₀ (t + 1))
      ≤ genLoss φ z (gdGenFrom φ' z η w₀ t)
        - η * (1 - η * β / 2) * margin z u₀ ^ 2 / (1 + c * ((n : ℝ) * genLoss φ z w₀)) ^ 2
          * genLoss φ z (gdGenFrom φ' z η w₀ t) ^ 2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hR0 := (genLoss_pos h z w₀).le
  have hM : 0 < 1 + c * ((n : ℝ) * genLoss φ z w₀) := by
    have := mul_nonneg h.c_nonneg (mul_nonneg hn hR0)
    linarith
  have hκ : 0 ≤ η * (1 - η * β / 2) := mul_nonneg hη.le (by linarith)
  have hstep := genLoss_step_le_of_smooth hβ hsm z hz hη (gdGenFrom φ' z η w₀ t)
  rw [← gdGenFrom_succ] at hstep
  have hB := margin_mul_genLoss_le_norm h z hu₀ (gdGenFrom φ' z η w₀ t)
  have hcomp := genLoss_le_mul_deriv h z (gdGenFrom φ' z η w₀ t)
    (genLoss_gdGenFrom_le_of_smooth hβ hsm z hz hη hηβ w₀ t)
  exact sub_sq_of_compare hγ hκ hM (genLoss_pos h z (gdGenFrom φ' z η w₀ t)).le hstep hB hcomp

/-- **The loss tends to zero along gradient descent from any starting point.** -/
theorem tendsto_genLoss_gdGenFrom_of_smooth [NeZero n] (h : IsTailLoss φ φ' a c K)
    (hβ : 0 ≤ β) (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hηβ : η * β < 2) (w₀ : V) :
    Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hR0 := (genLoss_pos h z w₀).le
  have hM : 0 < 1 + c * ((n : ℝ) * genLoss φ z w₀) := by
    have := mul_nonneg h.c_nonneg (mul_nonneg hn hR0)
    linarith
  have hκ : 0 < η * (1 - η * β / 2) := mul_pos hη (by linarith)
  have hpos : 0 < η * (1 - η * β / 2) * margin z u₀ ^ 2
      / (1 + c * ((n : ℝ) * genLoss φ z w₀)) ^ 2 :=
    div_pos (mul_pos hκ (pow_pos hγ 2)) (pow_pos hM 2)
  exact tendsto_zero_of_sub_sq (R := fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) hpos
    (fun t => genLoss_pos h z (gdGenFrom φ' z η w₀ t))
    (fun t => genLoss_gdGenFrom_succ_le_of_smooth h hβ hsm z hz hu₀ hγ hη hηβ w₀ t)

/-- **M3h.0 is proved.** -/
theorem m3h_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3h_0 z :=
  fun _ _ _ _ _ _ h hβ hsm hz hsep w₀ _ hη hηβ => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_genLoss_gdGenFrom_of_smooth h hβ hsm z hz hu₀ hγ hη hηβ w₀

end ImplicitBias
