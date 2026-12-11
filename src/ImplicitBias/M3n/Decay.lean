/-
# M3n proofs, part 5: decay of the samples that are not support vectors

Setting of `ImplicitBias/M3n/Growth.lean`. For `t` large and every sample `i` that is not a
support vector,

    φ' ⟪w t, z i⟫ ≤ K (t ^ (1 + ε))⁻¹        (`exists_decay_gen`).

* By `exists_growth`, `log t - D ≤ margin z (w t) ≤ γ ⟪w t, u₀⟫ ≤ γ ‖w t‖ ≤ log t + D`.
* The arithmetic of M3m (`exponent_bound`) then gives
  `⟪w t, z i⟫ ≤ -(1 + ε) log t + const` for a sample beyond the margin by `δ`.
* `⟪w t, z i⟫ ≤ -margin z (w t) ≤ D - log t`, which is below a fixed point `s₀` with
  `c φ(s₀) ≤ 1/2` once `t` is large; there `φ' ≤ B exp` (`ImplicitBias/M3n/Compare.lean`).
-/
import ImplicitBias.M3n.Growth
import ImplicitBias.M3n.Compare

open Filter Topology

namespace ImplicitBias

/-- `log t` is eventually above any given number. -/
theorem exists_log_ge (M : ℝ) : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M ≤ Real.log (t : ℝ) := by
  refine ⟨⌈Real.exp M⌉₊, fun t ht => ?_⟩
  have h1 : Real.exp M ≤ (t : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ht)
  have h2 := Real.log_le_log (Real.exp_pos M) h1
  rw [Real.log_exp] at h2
  exact h2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-- **Decay of the samples that are not support vectors.** -/
theorem exists_decay_gen [NeZero n] [FiniteDimensional ℝ V] (h : IsTailLoss φ φ' a c K)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (htend : Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0))
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    ∃ (T : ℕ) (ε Kd : ℝ), 1 ≤ T ∧ 0 < ε ∧ 0 ≤ Kd ∧ ∀ t : ℕ, T ≤ t →
      ∀ i, ¬ IsSupportVector z u₀ i →
        φ' (inner ℝ (gdGenFrom φ' z η w₀ t) (z i)) ≤ Kd * (((t : ℝ)) ^ (1 + ε))⁻¹ := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hγ4 : 0 < margin z u₀ ^ 4 := pow_pos hγ 4
  have h2γ : (2 * margin z u₀) ≠ 0 := (mul_pos two_pos hγ).ne'
  obtain ⟨δ, hδ, hgap⟩ := exists_gap z u₀
  obtain ⟨T₁, D, hT₁, hg⟩ := exists_growth h z hz hsep hη htend hu₀
  -- facts valid at every step `t ≥ T₁`
  have hfacts : ∀ t, T₁ ≤ t →
      Real.log (t : ℝ) - D ≤ margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀
        ∧ inner ℝ (gdGenFrom φ' z η w₀ t) u₀ ≤ ‖gdGenFrom φ' z η w₀ t‖
        ∧ margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ ≤ Real.log (t : ℝ) + D := by
    intro t ht
    obtain ⟨g1, g2⟩ := hg t ht
    have hm := margin_le_mul_inner z hsep hu₀ (gdGenFrom φ' z η w₀ t)
    have hN := real_inner_le_norm (gdGenFrom φ' z η w₀ t) u₀
    rw [hu₀.1, mul_one] at hN
    exact ⟨by linarith, hN, g2⟩
  have hD0 : 0 ≤ D := by
    obtain ⟨f1, f2, f3⟩ := hfacts T₁ (le_refl T₁)
    have := mul_le_mul_of_nonneg_left f2 hγ.le
    linarith
  -- a fixed point `s₀` in the tail, and the comparison with `exp` below it
  obtain ⟨T₂, hc, _, _, _⟩ := exists_restart h z hη htend
  have hs₀ := c_mul_le_half h z (gdGenFrom φ' z η w₀ T₂) hc
    ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨B, hB, hφ'⟩ := h.exists_deriv_le_mul_exp hs₀
  obtain ⟨T₃, hT₃⟩ := exists_log_ge
    (max D (D - inner ℝ (gdGenFrom φ' z η w₀ T₂) (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)))
  -- the constants of `exponent_bound`
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (2 * margin z u₀) = δ :=
    ⟨δ / (2 * margin z u₀), div_pos hδ (mul_pos two_pos hγ), div_mul_cancel₀ δ h2γ⟩
  obtain ⟨cc, hcc0, hcc⟩ : ∃ cc : ℝ, 0 ≤ cc
      ∧ cc * margin z u₀ ^ 4 = 2 * (2 * D * margin z u₀ ^ 2) :=
    ⟨2 * (2 * D * margin z u₀ ^ 2) / margin z u₀ ^ 4,
      div_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg zero_le_two hD0) hγ2.le))
        hγ4.le,
      div_mul_cancel₀ _ hγ4.ne'⟩
  have h4ε : (4 * ε) ≠ 0 := (mul_pos (by norm_num) hε0).ne'
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 ≤ d ∧ d * (4 * ε) = cc :=
    ⟨cc / (4 * ε), div_nonneg hcc0 (mul_nonneg (by norm_num) hε0.le), div_mul_cancel₀ cc h4ε⟩
  refine ⟨max T₁ T₃, ε, B * Real.exp ((1 + 3 * ε) * D + d), le_trans hT₁ (le_max_left _ _),
    hε0, mul_nonneg hB (Real.exp_pos _).le, fun t ht i hi => ?_⟩
  have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
  have ht3 : T₃ ≤ t := le_trans (le_max_right _ _) ht
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (le_trans hT₁ ht1)
  obtain ⟨f1, f2, f3⟩ := hfacts t ht1
  obtain ⟨g1, _⟩ := hg t ht1
  have hL := hT₃ t ht3
  have hLD : D ≤ Real.log (t : ℝ) := le_trans (le_max_left _ _) hL
  have hLs : D - inner ℝ (gdGenFrom φ' z η w₀ T₂) (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩)
      ≤ Real.log (t : ℝ) := le_trans (le_max_right _ _) hL
  have ha0 : 0 ≤ inner ℝ (gdGenFrom φ' z η w₀ t) u₀ := by
    have h0 : margin z u₀ * 0 ≤ margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ := by
      linarith
    exact le_of_mul_le_mul_left h0 hγ
  have h1 : margin z u₀ ^ 2
      * (Real.log (t : ℝ) - margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀)
      ≤ D * margin z u₀ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : Real.log (t : ℝ)
        - margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ ≤ D) hγ2.le
    linarith
  have h2 : margin z u₀ ^ 2 * (margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ))
      ≤ D * margin z u₀ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ) ≤ D) hγ2.le
    linarith
  have h3 := norm_orth_sq_le hu₀.1 (gdGenFrom φ' z η w₀ t)
  have h4 : margin z u₀ ^ 3
      * (‖gdGenFrom φ' z η w₀ t‖ - inner ℝ (gdGenFrom φ' z η w₀ t) u₀)
      ≤ 2 * D * margin z u₀ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left
      (by linarith : margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖
        - margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ ≤ 2 * D) hγ2.le
    nlinarith [hm]
  have hx := inner_le_of_gap z hz (hgap i hi) (gdGenFrom φ' z η w₀ t) ha0
  have hLb : 0 ≤ Real.log (t : ℝ) + D := by linarith
  have key := exponent_bound hγ hε0 hε (rfl : D * margin z u₀ ^ 2 = D * margin z u₀ ^ 2)
    hcc hd hx h1 h2 h3 h4 f2 hLb hd0
  have hexp := Real.exp_le_exp.mpr key
  rw [exp_neg_mul_log_add htR] at hexp
  -- the sample is below `s₀`
  have hmi := margin_le z (gdGenFrom φ' z η w₀ t) i
  have hbelow : inner ℝ (gdGenFrom φ' z η w₀ t) (z i)
      ≤ inner ℝ (gdGenFrom φ' z η w₀ T₂) (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) := by
    linarith
  have hφi := hφ' _ hbelow
  have hm := mul_le_mul_of_nonneg_left hexp hB
  exact le_trans hφi (le_trans hm (le_of_eq (mul_assoc _ _ _).symm))

end ImplicitBias
