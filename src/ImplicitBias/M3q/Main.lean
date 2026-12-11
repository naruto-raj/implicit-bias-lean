/-
# M3q proofs, part 9: M3q.2 and M3q.3

* M3q.2: `exists_rem_bound` with the certificate and direction `v` of `exists_cert_dir`, then
  the finitely many steps `3 ≤ t < T` (`exists_bound_of_eventually`).
* M3q.3: `exists_rem_bound` with `v = 0` (no degenerate support vectors), then the steps
  `1 ≤ t < T`.
-/
import ImplicitBias.M3q.Remainder

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3q.2 is proved.** -/
theorem m3q_2 [FiniteDimensional ℝ V] (z : Fin n → V) : M3q_2 z := by
  unfold M3q_2
  intro φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ u₀ hu₀
  obtain ⟨α, hα, hrep, hsl, v, hvo, hvd⟩ := exists_cert_dir z hsep hu₀
  obtain ⟨T, C, hT3, hC⟩ := exists_rem_bound z h hsep hL w₀ hη hηβ hu₀ hα hrep hsl hvo hvd
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set D' := |C| + 6 * margin z u₀ * ‖v‖ with hD'
  have hlg : ∀ t : ℕ, 3 ≤ t → 0 ≤ Real.log (Real.log (t : ℝ)) := fun t ht =>
    Real.log_nonneg (one_lt_log_of_three_le (by exact_mod_cast ht)).le
  have hmain : ∀ t : ℕ, T ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        - D' * (1 + Real.log (Real.log (t : ℝ))) ≤ 0 := by
    intro t ht
    have h1 := hC t ht
    have h2 := hlg t (le_trans hT3 ht)
    have h3 := mul_nonneg (abs_nonneg C) h2
    have h4 := le_abs_self C
    have h5 : 0 ≤ 6 * margin z u₀ * ‖v‖ := by positivity
    have e : D' * (1 + Real.log (Real.log (t : ℝ))) = |C| + 6 * margin z u₀ * ‖v‖
        + |C| * Real.log (Real.log (t : ℝ))
        + 6 * margin z u₀ * ‖v‖ * Real.log (Real.log (t : ℝ)) := by rw [hD']; ring
    rw [e]
    linarith
  obtain ⟨D'', hD''⟩ := exists_bound_of_eventually
    (fun t => ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
      - D' * (1 + Real.log (Real.log (t : ℝ)))) T 0 hmain
  refine ⟨|D''| + D', fun t ht => ?_⟩
  have h1 := hD'' t
  have h2 := hlg t ht
  have h3 := mul_nonneg (abs_nonneg D'') h2
  have h4 := le_abs_self D''
  have h5 : 0 ≤ D' := by positivity
  have h6 := mul_nonneg h5 h2
  nlinarith

/-- **M3q.3 is proved.** -/
theorem m3q_3 [FiniteDimensional ℝ V] (z : Fin n → V) : M3q_3 z := by
  unfold M3q_3
  intro φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ u₀ hu₀ α hα hrep hsl hpos
  obtain ⟨T, C, _, hC⟩ := exists_rem_bound z h hsep hL w₀ hη hηβ hu₀ hα hrep hsl (v := 0)
    (fun i _ => inner_zero_left _) (fun i hi h0 => absurd h0 (hpos i hi).ne')
  obtain ⟨D, hD⟩ := exists_bound_of_eventually
    (fun t => ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖) T C
    (fun t ht => by
      have := hC t ht
      simpa using this)
  exact ⟨D, fun t _ => hD t⟩

end ImplicitBias
