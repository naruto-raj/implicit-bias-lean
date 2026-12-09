/-
# M3i proofs: explicit rates for the margin and the direction (M3i.0 to M3i.3)

Everything is a rearrangement of facts proved for M3a and M3c:

* M3i.0 is the margin bound `mul_norm_gdExp_sub_le_margin` of M3a, multiplied by `γ²`;
* M3i.1: `exp (-‖w t‖) ≤ R_t` and `(1 + c t) R_t ≤ 1` give `1 + c t ≤ exp ‖w t‖`;
* M3i.3: homogeneity of the margin and M3i.0 give `γ² ‖w t‖ (γ - margin ŵ_t) ≤ C`; the gap
  is nonnegative, so `‖w t‖` can be replaced by the smaller `log (1 + c t)`;
* M3i.2: Lemma A of M3a turns the margin gap into the squared distance to `u₀`.
-/
import ImplicitBias.Spec.M3i
import ImplicitBias.M3a.Direction
import ImplicitBias.M3a.Existence

namespace ImplicitBias

/-- From `γ² (γ N - m) ≤ C`, `m / N ≤ M`, `M ≤ γ` and `ℓ ≤ N`: `γ² ℓ (γ - M) ≤ C`. -/
theorem gap_rate_of_le {γ N m M C ℓ : ℝ} (hγ2 : 0 ≤ γ ^ 2) (hN : 0 < N)
    (h0 : γ ^ 2 * (γ * N - m) ≤ C) (hhom : N⁻¹ * m ≤ M) (hM : M ≤ γ) (hℓ : ℓ ≤ N) :
    γ ^ 2 * ℓ * (γ - M) ≤ C := by
  have h1 := mul_le_mul_of_nonneg_left hhom (mul_nonneg hγ2 hN.le)
  have e2 : γ ^ 2 * N * (N⁻¹ * m) = γ ^ 2 * m := by
    rw [mul_assoc, ← mul_assoc N, mul_inv_cancel₀ hN.ne', one_mul]
  rw [e2] at h1
  have hx := mul_le_mul_of_nonneg_right hℓ (mul_nonneg hγ2 (sub_nonneg.mpr hM))
  nlinarith [h0, h1, hx]

/-- From `γ d ≤ 4 (γ - M)` and `γ² ℓ (γ - M) ≤ C`: `γ³ ℓ d ≤ 4 C`. -/
theorem dir_rate_of_gap {γ ℓ d M C : ℝ} (hγ2 : 0 ≤ γ ^ 2) (hℓ0 : 0 ≤ ℓ)
    (hA : γ * d ≤ 4 * (γ - M)) (h3 : γ ^ 2 * ℓ * (γ - M) ≤ C) : γ ^ 3 * ℓ * d ≤ 4 * C := by
  have h := mul_le_mul_of_nonneg_left hA (mul_nonneg hγ2 hℓ0)
  nlinarith [h, h3]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- M3i.0 with the margin assumed positive. -/
theorem margin_gap_gdExp_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (t : ℕ) :
    margin z u₀ ^ 2 * (margin z u₀ * ‖gdExp z η t‖ - margin z (gdExp z η t))
      ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := by
  have h := mul_norm_gdExp_sub_le_margin z hz hu₀ hγ hη hη1 t
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hD : 3 * η / margin z u₀ ^ 2 * margin z u₀ ^ 2 = 3 * η := div_mul_cancel₀ _ hγ2.ne'
  have hm := mul_le_mul_of_nonneg_left h hγ2.le
  nlinarith [hm, hD]

/-- M3i.1 with the margin assumed positive. -/
theorem log_le_norm_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (t : ℕ) :
    Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) ≤ ‖gdExp z η t‖ := by
  have hc0 : 0 ≤ η * margin z u₀ ^ 2 / 4 :=
    div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (by norm_num)
  have ht : 0 ≤ (t : ℝ) := Nat.cast_nonneg t
  have hct := mul_nonneg hc0 ht
  have hpos : 0 < 1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ) := by linarith
  have h1 := one_add_mul_expLoss_gdExp_le z hz hu₀ hγ hη hη1 t
  have h2 := exp_neg_norm_le_expLoss z hz (gdExp z η t)
  have hmul : (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) * Real.exp (-‖gdExp z η t‖) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left h2 hpos.le) h1
  have hE := Real.exp_pos ‖gdExp z η t‖
  have e : Real.exp (-‖gdExp z η t‖) * Real.exp ‖gdExp z η t‖ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right hmul hE.le
  rw [mul_assoc, e, mul_one, one_mul] at h3
  have hlog := Real.log_le_log hpos h3
  rwa [Real.log_exp] at hlog

/-- M3i.3 with the margin assumed positive. -/
theorem margin_gap_rate_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) :
    margin z u₀ ^ 2 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
        * (margin z u₀ - margin z ((‖gdExp z η t‖)⁻¹ • gdExp z η t))
      ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := by
  have hne : gdExp z η t ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs]
    exact gdExp_succ_ne_zero z hγ hη s
  have hN : 0 < ‖gdExp z η t‖ := norm_pos_iff.mpr hne
  have hunit : ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hhom := mul_margin_le_margin_smul z (gdExp z η t) (inv_nonneg.mpr hN.le)
  have hM := hu₀.2 ((‖gdExp z η t‖)⁻¹ • gdExp z η t) (le_of_eq hunit)
  exact gap_rate_of_le (sq_nonneg _) hN (margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t) hhom hM
    (log_le_norm_gdExp z hz hu₀ hγ hη hη1 t)

/-- M3i.2 with the margin assumed positive. -/
theorem direction_rate_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {t : ℕ} (ht : 1 ≤ t) :
    margin z u₀ ^ 3 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
        * ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀‖ ^ 2
      ≤ 4 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) := by
  have hne : gdExp z η t ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs]
    exact gdExp_succ_ne_zero z hγ hη s
  have hN : 0 < ‖gdExp z η t‖ := norm_pos_iff.mpr hne
  have hunit : ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hM := hu₀.2 ((‖gdExp z η t‖)⁻¹ • gdExp z η t) (le_of_eq hunit)
  have hA := mul_norm_sub_sq_le z hu₀ hunit (sub_nonneg.mpr hM)
    (le_of_eq (sub_sub_cancel _ _))
  have hc0 : 0 ≤ η * margin z u₀ ^ 2 / 4 :=
    div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (by norm_num)
  have hct := mul_nonneg hc0 (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ))
  have hℓ0 : 0 ≤ Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) :=
    Real.log_nonneg (by linarith)
  exact dir_rate_of_gap (sq_nonneg _) hℓ0 hA (margin_gap_rate_gdExp z hz hu₀ hγ hη hη1 ht)

/-! ### The statements of `Spec/M3i.lean` -/

/-- **M3i.0 is proved.** -/
theorem m3i_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3i_0 z :=
  fun hz hsep _ hη hη1 u₀ hu₀ t => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t

/-- **M3i.1 is proved.** -/
theorem m3i_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3i_1 z :=
  fun hz hsep _ hη hη1 u₀ hu₀ t => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact log_le_norm_gdExp z hz hu₀ hγ hη hη1 t

/-- **M3i.2 is proved.** -/
theorem m3i_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3i_2 z :=
  fun hz hsep _ hη hη1 u₀ hu₀ _ ht => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact direction_rate_gdExp z hz hu₀ hγ hη hη1 ht

/-- **M3i.3 is proved.** -/
theorem m3i_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3i_3 z :=
  fun hz hsep _ hη hη1 u₀ hu₀ _ ht => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact margin_gap_rate_gdExp z hz hu₀ hγ hη hη1 ht

end ImplicitBias
