/-
# M3n proofs, part 3: the iterates grow like `log t / γ` (M3n.2)

Setting of `ImplicitBias/M3n/Rates.lean`. By M3n.1 there are `c₁ > 0`, `c₂` with
`c₁ ≤ t R_t ≤ c₂` for `t ≥ 1`. Restart at a step `T` where the conditions of M3g hold.

* lower side: `log a - log (n R_t) ≤ margin z (w t)` (M3g), so
  `log t - (log n + log c₂ - log a) ≤ margin z (w t)`;
* upper side: the potential of M3g does not increase from step `T` on, so
  `γ² log R_t + γ³ ‖w t‖ ≤ P`, and `log c₁ - log t ≤ log R_t`.

`exists_growth` packages both for `t` large; it is used again for M3n.3. M3n.2 follows with
`margin z w ≤ γ ⟪w, u₀⟫ ≤ γ ‖w‖` and the lemma on finitely many early steps.
-/
import ImplicitBias.M3n.Rates
import ImplicitBias.M3g.Direction
import ImplicitBias.M3l.Growth
import ImplicitBias.M3m.Exponent

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-- **Growth of the iterates, for `t` large.** There are `T ≥ 1` and `D` such that, for
`t ≥ T`, `log t - D ≤ margin z (w t)` and `γ ‖w t‖ ≤ log t + D`. -/
theorem exists_growth [NeZero n] [FiniteDimensional ℝ V] (h : IsTailLoss φ φ' a c K)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (htend : Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0))
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    ∃ (T : ℕ) (D : ℝ), 1 ≤ T ∧ ∀ t, T ≤ t →
      Real.log (t : ℝ) - D ≤ margin z (gdGenFrom φ' z η w₀ t)
        ∧ margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ ≤ Real.log (t : ℝ) + D := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨c₁, c₂, hc₁, hr⟩ := m3n_1 z φ φ' a c K h hz hsep w₀ η hη htend
  obtain ⟨T, hc, h2, hK, hlt⟩ := exists_restart h z hη htend
  obtain ⟨P, hP⟩ : ∃ P : ℝ, ∀ k : ℕ,
      margin z u₀ ^ 2
          * Real.log (genLoss φ z (gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) k))
        + margin z u₀ ^ 3 * ‖gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) k‖
        + (8 * K * η + 6 * (2 * c * (n : ℝ)))
          * genLoss φ z (gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) k) ≤ P :=
    ⟨_, fun k => potential_gdGenFrom_le h z hz hu₀ hγ hη hc h2 hK k⟩
  have hA : 0 ≤ 8 * K * η + 6 * (2 * c * (n : ℝ)) := by
    have hKη := mul_nonneg h.K_nonneg hη.le
    have hcn := mul_nonneg h.c_nonneg hnpos.le
    linarith
  refine ⟨T + 1,
    max (Real.log (n : ℝ) + Real.log c₂ - Real.log a)
      ((P - margin z u₀ ^ 2 * Real.log c₁) / margin z u₀ ^ 2),
    Nat.le_add_left 1 T, fun t ht => ?_⟩
  have hT : T ≤ t := le_trans (Nat.le_succ T) ht
  have ht1 : 1 ≤ t := le_trans (Nat.le_add_left 1 T) ht
  have ht0 : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have e : t - T + T = t := Nat.sub_add_cancel hT
  have hR := genLoss_pos h z (gdGenFrom φ' z η w₀ t)
  obtain ⟨hlo, hhi⟩ := hr t ht1
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (mul_pos ht0 hR) hhi
  -- logarithms of the two rates
  have hlogmul : Real.log ((t : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t))
      = Real.log (t : ℝ) + Real.log (genLoss φ z (gdGenFrom φ' z η w₀ t)) :=
    Real.log_mul ht0.ne' hR.ne'
  have hlog_hi := Real.log_le_log (mul_pos ht0 hR) hhi
  have hlog_lo := Real.log_le_log hc₁ hlo
  rw [hlogmul] at hlog_hi hlog_lo
  -- the loss stays below its value at step `T`
  have hle := genLoss_gdGenFrom_le h z hz hη hc h2 hK (t - T)
  rw [gdGenFrom_add', e] at hle
  have hlt' : (n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t) < a :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hnpos.le) hlt
  constructor
  · have hmar := log_sub_log_le_margin h z (gdGenFrom φ' z η w₀ t) hlt'
    rw [Real.log_mul hnpos.ne' hR.ne'] at hmar
    have hmx := le_max_left (Real.log (n : ℝ) + Real.log c₂ - Real.log a)
      ((P - margin z u₀ ^ 2 * Real.log c₁) / margin z u₀ ^ 2)
    linarith
  · have hpot := hP (t - T)
    rw [gdGenFrom_add', e] at hpot
    have hAR := mul_nonneg hA hR.le
    have hm := mul_le_mul_of_nonneg_left hlog_lo hγ2.le
    have hD : (P - margin z u₀ ^ 2 * Real.log c₁) / margin z u₀ ^ 2 * margin z u₀ ^ 2
        = P - margin z u₀ ^ 2 * Real.log c₁ := div_mul_cancel₀ _ hγ2.ne'
    have key : margin z u₀ ^ 2
        * (margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ)
            - (P - margin z u₀ ^ 2 * Real.log c₁) / margin z u₀ ^ 2) ≤ 0 := by
      nlinarith [hpot, hAR, hm, hD]
    have hk := nonpos_of_pos_mul_nonpos hγ2 key
    have hmx := le_max_right (Real.log (n : ℝ) + Real.log c₂ - Real.log a)
      ((P - margin z u₀ ^ 2 * Real.log c₁) / margin z u₀ ^ 2)
    linarith

/-- **M3n.2 is proved.** -/
theorem m3n_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_2 z :=
  fun φ φ' a c K h hz hsep w₀ η hη htend u₀ hu₀ => by
    obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
    obtain ⟨T, D, _, hg⟩ := exists_growth h z hz hsep hη htend hu₀
    obtain ⟨D', hD'⟩ := exists_bound_of_eventually
      (fun t => max
        |margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ - Real.log (t : ℝ)|
        |margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ)|) T D
      (fun t ht => by
        obtain ⟨h1, h2⟩ := hg t ht
        have h3 := margin_le_mul_inner z hsep hu₀ (gdGenFrom φ' z η w₀ t)
        have h4 := real_inner_le_norm (gdGenFrom φ' z η w₀ t) u₀
        rw [hu₀.1, mul_one] at h4
        have h5 := mul_le_mul_of_nonneg_left h4 hγ.le
        exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
          (abs_le.mpr ⟨by linarith, by linarith⟩))
    refine ⟨D', fun t _ => ?_⟩
    have hd : max
        |margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ - Real.log (t : ℝ)|
        |margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ)| ≤ D' := hD' t
    exact ⟨le_trans (le_max_left _ _) hd, le_trans (le_max_right _ _) hd⟩

end ImplicitBias
