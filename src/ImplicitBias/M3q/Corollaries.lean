/-
# M3q proofs, part 10: M3q.4 and M3q.5

* M3q.4: for almost every dataset a dual certificate is positive on every support vector
  (M3o.0), so M3q.3 applies.
* M3q.5: by M3q.2, `x t = (a γ / log t) • w t` satisfies `‖x t - u₀‖ ≤ D (1 + log log t) / log t`,
  which tends to `0`; `w t / ‖w t‖ = x t / ‖x t‖ → u₀ / ‖u₀‖ = u₀`.
-/
import ImplicitBias.M3q.Main
import ImplicitBias.M3o.Main

open Filter Topology MeasureTheory

namespace ImplicitBias

/-- **M3q.4 is proved.** -/
theorem m3q_4 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) [NeZero n] : M3q_4 V n := by
  unfold M3q_4
  have h0 := m3o_0 V n
  unfold M3o_0 at h0
  filter_upwards [h0] with z hz hsep φ φ' β c a μp μm up um h L hL w₀ η hη hηβ u₀ hu₀
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  exact m3q_3 z φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ u₀ hu₀ α hα hrep hsl
    (hz hsep u₀ hu₀ α hα hrep hsl)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `(1 + log L) / L → 0`. -/
theorem tendsto_one_add_log_div : Tendsto (fun L : ℝ => (1 + Real.log L) / L) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h3 := h2.add h1
  simp only [pow_one, one_mul, add_zero] at h3
  refine h3.congr' (Eventually.of_forall fun L => ?_)
  simp only
  rw [add_div, one_div]

/-- **M3q.5 is proved.** -/
theorem m3q_5 [FiniteDimensional ℝ V] (z : Fin n → V) : M3q_5 z := by
  unfold M3q_5
  intro φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ u₀ hu₀
  obtain ⟨D, hD⟩ := m3q_2 z φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ u₀ hu₀
  obtain ⟨_, ha, _, _, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set k := a * margin z u₀ with hk
  have hk0 : 0 < k := mul_pos ha hγ
  set w := fun t => gdGenFrom φ' z η w₀ t with hw
  set x : ℕ → V := fun t => (k / Real.log (t : ℝ)) • w t with hx
  have hlogt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg := (tendsto_one_add_log_div.comp hlogt).const_mul D
  rw [mul_zero] at hg
  have hev3 : ∀ᶠ t : ℕ in atTop, 3 ≤ t := eventually_ge_atTop 3
  -- `x t → u₀`
  have hxu : Tendsto x atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun t => norm_nonneg _) ?_
    filter_upwards [hev3] with t ht
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hl := one_lt_log_of_three_le h3
    have hl0 : 0 < Real.log (t : ℝ) := by linarith
    have e : x t - u₀ = (Real.log (t : ℝ))⁻¹ • (k • w t - Real.log (t : ℝ) • u₀) := by
      simp only [hx, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ hl0.ne', one_smul, div_eq_mul_inv, mul_comm k]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl0)]
    have h1 := hD t ht
    simp only [Function.comp, mul_div_assoc']
    rw [le_div_iff₀ hl0]
    have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hl0).le
    calc (Real.log (t : ℝ))⁻¹ * ‖k • w t - Real.log (t : ℝ) • u₀‖ * Real.log (t : ℝ)
        = ‖k • w t - Real.log (t : ℝ) • u₀‖ := by field_simp
      _ ≤ D * (1 + Real.log (Real.log (t : ℝ))) := h1
  have hxn : Tendsto (fun t => ‖x t‖) atTop (𝓝 1) := by
    have := hxu.norm
    rwa [hu₀.1] at this
  -- `x t ≠ 0`, hence `w t ≠ 0`, from some step on
  have hevx : ∀ᶠ t in atTop, 3 ≤ t ∧ (1 / 2 : ℝ) < ‖x t‖ :=
    hev3.and (hxn.eventually (lt_mem_nhds (by norm_num)))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevx
  refine ⟨⟨T, fun t ht hw0 => ?_⟩, ?_⟩
  · obtain ⟨_, h2⟩ := hT t ht
    have : x t = 0 := by
      show (k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t = 0
      rw [hw0, smul_zero]
    rw [this, norm_zero] at h2
    norm_num at h2
  · have hlim := (hxn.inv₀ one_ne_zero).smul hxu
    rw [inv_one, one_smul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev3] with t ht
    have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hl0 : 0 < Real.log (t : ℝ) := by linarith [one_lt_log_of_three_le h3]
    have hs : 0 < k / Real.log (t : ℝ) := div_pos hk0 hl0
    show ‖(k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t‖⁻¹
        • ((k / Real.log (t : ℝ)) • gdGenFrom φ' z η w₀ t)
      = ‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
    congr 1
    by_cases hG : ‖gdGenFrom φ' z η w₀ t‖ = 0
    · simp [hG]
    · field_simp

end ImplicitBias
