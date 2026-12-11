/-
# M3l proofs, part 3: `w t = ŵ log t + ρ t` with `ρ` bounded (M3l.3), and `ŵ` (M3l.4)

Paper plan: `docs/proof-M3l.md`, Steps 6 and 7.

* M3l.3: `γ • w - log t • u₀ = γ • (w - ⟪w, u₀⟫ • u₀) + (γ ⟪w, u₀⟫ - log t) • u₀`. The first
  part is bounded by M3j.1 (with `(∑ α) γ = 1` from M3k.1), the second by M3l.1.
* M3l.4: `-⟪γ⁻¹ • u₀, z i⟫ = γ⁻¹ · (-⟪u₀, z i⟫) ≥ 1`; and `-⟪w, z i⟫ ≥ 1` for all `i` gives
  `1 ≤ margin w ≤ γ ‖w‖`, so `‖w‖ ≥ γ⁻¹ = ‖γ⁻¹ • u₀‖`.
-/
import ImplicitBias.M3l.Growth
import ImplicitBias.M3j.Ray

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The splitting of Step 6, as a norm inequality. -/
theorem norm_smul_sub_smul_le {u₀ : V} (hunit : ‖u₀‖ = 1) {γ : ℝ} (hγ : 0 < γ) (L : ℝ)
    (w : V) :
    ‖γ • w - L • u₀‖ ≤ γ * ‖w - inner ℝ w u₀ • u₀‖ + |γ * inner ℝ w u₀ - L| := by
  have hsplit : γ • w - L • u₀
      = γ • (w - inner ℝ w u₀ • u₀) + (γ * inner ℝ w u₀ - L) • u₀ := by
    rw [smul_sub, smul_smul, sub_smul]
    abel
  have e2 : ‖γ • (w - inner ℝ w u₀ • u₀)‖ + ‖(γ * inner ℝ w u₀ - L) • u₀‖
      = γ * ‖w - inner ℝ w u₀ • u₀‖ + |γ * inner ℝ w u₀ - L| := by
    rw [norm_smul, norm_smul, hunit, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hγ]
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (le_of_eq e2)

/-- **M3l.3 is proved.** -/
theorem m3l_3 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3l_3 z :=
  fun hz hsep η hη hη1 u₀ hu₀ α κ hκ hα hrep hsl hκv t ht => by
    obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
    have hA := sum_mul_margin_cert z hu₀.1 hrep hsl
    have hv := orth_bound_gdExp z hz hu₀ hγ hη hη1 hα hrep hsl hκv t
    have g1 := (growth_gdExp z hz hsep hη hη1 hu₀ ht).1
    have hn := norm_smul_sub_smul_le hu₀.1 hγ (Real.log (t : ℝ)) (gdExp z η t)
    have hκγ : 0 ≤ κ * margin z u₀ ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
    have s1 := mul_le_mul_of_nonneg_left hn hκγ
    have s2 := mul_le_mul_of_nonneg_left hv hγ.le
    have s3 := mul_le_mul_of_nonneg_left g1 hκ.le
    have e : margin z u₀ * (2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η))
        = 2 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)
          * ((∑ i, α i) * margin z u₀) := by ring
    rw [e, hA, mul_one] at s2
    nlinarith [s1, s2, s3]

/-- **M3l.4 is proved.** -/
theorem m3l_4 [NeZero n] (z : Fin n → V) : M3l_4 z := by
  unfold M3l_4
  intro hsep u₀ hu₀
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hinv : 0 ≤ (margin z u₀)⁻¹ := inv_nonneg.mpr hγ.le
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · rw [real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_left (margin_le z u₀ i) hinv
    rw [inv_mul_cancel₀ hγ.ne', mul_neg] at h
    exact h
  · have h1 : 1 ≤ margin z w := (le_margin_iff z w 1).mpr hw
    have h2 := margin_le_mul_norm z hu₀ w
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) hinv
    rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at h3
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hγ, hu₀.1, mul_one]
    exact h3

end ImplicitBias
