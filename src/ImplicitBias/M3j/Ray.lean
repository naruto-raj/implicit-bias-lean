/-
# M3j proofs, part 2: bounded distance to the ray, and the `1 / log t` rate (M3j.1, M3j.2)

* `orth_bound_of_cert`: for any `w` with `γ² (γ ‖w‖ - margin w) ≤ C`, a certificate gives
  `κ γ² ‖w - ⟪w, u₀⟫ u₀‖ ≤ 2 (∑ α) C`. No dynamics.
* `norm_mul_dir_sub_le`: if `⟪w, u₀⟫ ≥ 0` and `w ≠ 0` then
  `‖w‖ · ‖w / ‖w‖ - u₀‖ ≤ 2 ‖w - ⟪w, u₀⟫ u₀‖`.
* M3j.1 and M3j.2 apply these to the iterates, with M3i.0 and M3i.1.
-/
import ImplicitBias.M3i.Rates
import ImplicitBias.M3j.Certificate

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- **The orthogonal part is bounded.** -/
theorem orth_bound_of_cert [NeZero n] (z : Fin n → V) {u₀ : V} (hunit : ‖u₀‖ = 1)
    {α : Fin n → ℝ} {κ γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i) (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - γ) = 0)
    (hκv : ∀ v : V, inner ℝ v u₀ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (z i)|)
    (w : V) (h0 : γ ^ 2 * (γ * ‖w‖ - margin z w) ≤ C) :
    κ * γ ^ 2 * ‖w - inner ℝ w u₀ • u₀‖ ≤ 2 * (∑ i, α i) * C := by
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ 2
  have hv0 : inner ℝ (w - inner ℝ w u₀ • u₀) u₀ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit]
    ring
  have ha : inner ℝ w u₀ ≤ ‖w‖ := by
    have h := real_inner_le_norm w u₀
    rwa [hunit, mul_one] at h
  have hsumx : ∑ i, α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i) = 0 := by
    have h := inner_cert z hrep (w - inner ℝ w u₀ • u₀)
    rw [hv0] at h
    linarith
  have hper : ∀ i, γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) ≤ α i * C := by
    intro i
    have hx : inner ℝ (w - inner ℝ w u₀ • u₀) (z i)
        = inner ℝ w (z i) - inner ℝ w u₀ * inner ℝ u₀ (z i) := by
      rw [inner_sub_left, real_inner_smul_left]
    have p1 := mul_le_mul_of_nonneg_left (margin_le z w i) (mul_nonneg hγ2.le (hα i))
    have p2 := mul_le_mul_of_nonneg_left ha (mul_nonneg (pow_nonneg hγ.le 3) (hα i))
    have p3 := mul_le_mul_of_nonneg_left h0 (hα i)
    have p4 : γ ^ 2 * inner ℝ w u₀ * (α i * (-inner ℝ u₀ (z i) - γ)) = 0 := by
      rw [hsl i, mul_zero]
    rw [hx]
    nlinarith [p1, p2, p3, p4]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      γ ^ 2 * (α i * |inner ℝ (w - inner ℝ w u₀ • u₀) (z i)|)
        ≤ 2 * (α i * C) - γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) := by
    intro i _
    have hp := hper i
    have hαC := mul_nonneg (hα i) hC
    rcases le_total 0 (inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      linarith
    · rw [abs_of_nonpos hx0]
      nlinarith [hp, hαC]
  have hsum := Finset.sum_le_sum hterm
  have e2 : ∑ i, (2 * (α i * C) - γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)))
      = 2 * ((∑ i, α i) * C)
        - γ ^ 2 * ∑ i, α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [e2, ← Finset.mul_sum, hsumx, mul_zero, sub_zero] at hsum
  have hκ := mul_le_mul_of_nonneg_left (hκv _ hv0) hγ2.le
  nlinarith [hκ, hsum]

/-- If `⟪w, u₀⟫ ≥ 0` and `w ≠ 0`: `‖w‖ · ‖w / ‖w‖ - u₀‖ ≤ 2 ‖w - ⟪w, u₀⟫ u₀‖`. -/
theorem norm_mul_dir_sub_le {u₀ w : V} (hunit : ‖u₀‖ = 1) (ha0 : 0 ≤ inner ℝ w u₀)
    (hw : w ≠ 0) :
    ‖w‖ * ‖(‖w‖)⁻¹ • w - u₀‖ ≤ 2 * ‖w - inner ℝ w u₀ • u₀‖ := by
  have hN : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have ha : inner ℝ w u₀ ≤ ‖w‖ := by
    have h := real_inner_le_norm w u₀
    rwa [hunit, mul_one] at h
  have hNle : ‖w‖ ≤ ‖w - inner ℝ w u₀ • u₀‖ + inner ℝ w u₀ := by
    have h := norm_add_le (w - inner ℝ w u₀ • u₀) (inner ℝ w u₀ • u₀)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0, hunit, mul_one] at h
    exact h
  have hdiff : ‖w - ‖w‖ • u₀‖ ≤ ‖w - inner ℝ w u₀ • u₀‖ + (‖w‖ - inner ℝ w u₀) := by
    have e : w - ‖w‖ • u₀ = (w - inner ℝ w u₀ • u₀) + (inner ℝ w u₀ - ‖w‖) • u₀ := by
      rw [sub_smul]
      abel
    have h := norm_add_le (w - inner ℝ w u₀ • u₀) ((inner ℝ w u₀ - ‖w‖) • u₀)
    rw [← e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ha), hunit, mul_one,
      neg_sub] at h
    exact h
  have hscale : ‖w - ‖w‖ • u₀‖ = ‖w‖ * ‖(‖w‖)⁻¹ • w - u₀‖ := by
    have e2 : w - ‖w‖ • u₀ = ‖w‖ • ((‖w‖)⁻¹ • w - u₀) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  linarith

variable [NeZero n]

/-- M3j.1 with the margin assumed positive. -/
theorem orth_bound_gdExp (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    {α : Fin n → ℝ} {κ : ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hκv : ∀ v : V, inner ℝ v u₀ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (z i)|) (t : ℕ) :
    κ * margin z u₀ ^ 2 * ‖gdExp z η t - inner ℝ (gdExp z η t) u₀ • u₀‖
      ≤ 2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) := by
  have hC : 0 ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := by
    have h1 := mul_nonneg (sq_nonneg (margin z u₀)) (Real.log_natCast_nonneg n)
    linarith
  exact orth_bound_of_cert z hu₀.1 hγ hC hα hrep hsl hκv (gdExp z η t)
    (margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t)

/-- **M3j.1 is proved.** -/
theorem m3j_1 [FiniteDimensional ℝ V] (z : Fin n → V) : M3j_1 z :=
  fun hz hsep _ hη hη1 u₀ hu₀ _ _ _ hα hrep hsl hκv t => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact orth_bound_gdExp z hz hu₀ hγ hη hη1 hα hrep hsl hκv t

/-- **M3j.2 is proved.** -/
theorem m3j_2 [FiniteDimensional ℝ V] (z : Fin n → V) : M3j_2 z :=
  fun hz hsep η hη hη1 u₀ hu₀ α κ hκ hα hrep hsl hκv t ht => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hne : gdExp z η t ≠ 0 := by
      obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [hs]
      exact gdExp_succ_ne_zero z hγ hη s
    have ha0 : 0 ≤ inner ℝ (gdExp z η t) u₀ := by
      rw [real_inner_comm]
      exact inner_gdExp_nonneg z hγ hη t
    have hv := orth_bound_gdExp z hz hu₀ hγ hη hη1 hα hrep hsl hκv t
    have hdir := norm_mul_dir_sub_le hu₀.1 ha0 hne
    have hℓ := log_le_norm_gdExp z hz hu₀ hγ hη hη1 t
    have h1 := mul_le_mul_of_nonneg_right hℓ
      (norm_nonneg ((‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀))
    have hκγ : 0 ≤ κ * margin z u₀ ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hdir) hκγ
    nlinarith [h2, hv]

end ImplicitBias
