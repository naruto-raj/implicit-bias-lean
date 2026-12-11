/-
# M3l proofs, part 2: `γ ⟪w t, u₀⟫` and `γ ‖w t‖` are `log t` up to a constant (M3l.1, M3l.2)

Paper plan: `docs/proof-M3l.md`, Steps 3 to 5. With `m = margin (w t)`, `R = R (w t)`:

* `-(log n + log R) ≤ m ≤ -log R` (largest term; all terms);
* `m ≤ γ ⟪w t, u₀⟫ ≤ γ ‖w t‖` (the first from the dual certificate of M3k.0), and
  `γ² (γ ‖w t‖ - m) ≤ γ² log n + 3 η` (M3i.0);
* `log (η γ²) + log t + log R ≤ log 4` (M3c.0) and `log γ² ≤ log 5 + log t + log R` (M3l.0).

The arithmetic that combines them is `growth_of_bounds`, a statement about real numbers.
-/
import ImplicitBias.M3l.Loss
import ImplicitBias.M3i.Rates
import ImplicitBias.M3k.Duality

namespace ImplicitBias

/-- The arithmetic of Step 5, with every logarithm replaced by a real number. -/
theorem growth_of_bounds {γ η a N m L lR ln lηγ lγ l4 l5 : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (h1 : m ≤ γ * a) (h2 : a ≤ N) (h3 : γ ^ 2 * (γ * N - m) ≤ γ ^ 2 * ln + 3 * η)
    (h4 : -(ln + lR) ≤ m) (h5 : m ≤ -lR) (h6 : lηγ + L + lR ≤ l4) (h7 : lγ ≤ l5 + L + lR)
    (h8 : lηγ ≤ lγ) (h9 : l4 ≤ l5) :
    γ ^ 2 * |γ * a - L| ≤ γ ^ 2 * (ln + l5 - lηγ) + 3 * η
      ∧ γ ^ 2 * |γ * N - L| ≤ γ ^ 2 * (ln + l5 - lηγ) + 3 * η := by
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have haN : γ * a - L ≤ γ * N - L :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left h2 hγ.le) L
  have hm : m ≤ l5 + L - lηγ := by linarith
  have hup : γ ^ 2 * (γ * N - L) ≤ γ ^ 2 * (ln + l5 - lηγ) + 3 * η := by
    have h := mul_le_mul_of_nonneg_left hm hγ2
    nlinarith [h, h3]
  have hlo0 : -(ln + l5 - lηγ) ≤ γ * a - L := by linarith
  have hlo : -(γ ^ 2 * (ln + l5 - lηγ) + 3 * η) ≤ γ ^ 2 * (γ * a - L) := by
    have h := mul_le_mul_of_nonneg_left hlo0 hγ2
    nlinarith [h, hη]
  have hmono := mul_le_mul_of_nonneg_left haN hγ2
  have habs : ∀ x : ℝ, γ ^ 2 * |x| = |γ ^ 2 * x| := fun x => by
    rw [abs_mul, abs_of_nonneg hγ2]
  refine ⟨?_, ?_⟩
  · rw [habs, abs_le]
    exact ⟨hlo, le_trans hmono hup⟩
  · rw [habs, abs_le]
    exact ⟨le_trans hlo hmono, hup⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- `R w ≤ exp (-margin w)`: every term of the average is at most `exp (-margin w)`. -/
theorem expLoss_le_exp_neg_margin [NeZero n] (z : Fin n → V) (w : V) :
    expLoss z w ≤ Real.exp (-margin z w) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (inner ℝ w (z i)) ≤ Real.exp (-margin z w) := by
    intro i _
    have h := margin_le z w i
    exact Real.exp_le_exp.mpr (by linarith)
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← natCast_mul_expLoss z w] at hs
  exact le_of_mul_le_mul_left hs hn

/-- `margin w ≤ γ ⟪w, u₀⟫` for every `w`, by the dual certificate of M3k.0. -/
theorem margin_le_mul_inner [NeZero n] (z : Fin n → V) (hsep : Separable z) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (w : V) : margin z w ≤ margin z u₀ * inner ℝ w u₀ := by
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  have hA := sum_mul_margin_cert z hu₀.1 hrep hsl
  have hip := inner_cert z hrep w
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      α i * margin z w ≤ α i * (-inner ℝ w (z i)) :=
    fun i _ => mul_le_mul_of_nonneg_left (margin_le z w i) (hα i)
  have hs := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, sum_mul_neg, ← hip] at hs
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have h := mul_le_mul_of_nonneg_left hs hγ.le
  have e : margin z u₀ * ((∑ i, α i) * margin z w)
      = (∑ i, α i) * margin z u₀ * margin z w := by ring
  rw [e, hA, one_mul] at h
  exact h

/-- M3l.1 and M3l.2 together. -/
theorem growth_gdExp [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) {t : ℕ} (ht : 1 ≤ t) :
    margin z u₀ ^ 2 * |margin z u₀ * inner ℝ (gdExp z η t) u₀ - Real.log (t : ℝ)|
        ≤ margin z u₀ ^ 2
            * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η
      ∧ margin z u₀ ^ 2 * |margin z u₀ * ‖gdExp z η t‖ - Real.log (t : ℝ)|
        ≤ margin z u₀ ^ 2
            * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hηγ : 0 < η * margin z u₀ ^ 2 := mul_pos hη hγ2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hR : 0 < expLoss z (gdExp z η t) := expLoss_pos z _
  -- the five facts about `margin (w t)`
  have h1 := margin_le_mul_inner z hsep hu₀ (gdExp z η t)
  have h2 : inner ℝ (gdExp z η t) u₀ ≤ ‖gdExp z η t‖ := by
    have h := real_inner_le_norm (gdExp z η t) u₀
    rw [hu₀.1, mul_one] at h
    exact h
  have h3 := margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t
  have h4 := neg_log_le_margin z (gdExp z η t)
  rw [Real.log_mul hn.ne' hR.ne'] at h4
  have h5 : margin z (gdExp z η t) ≤ -Real.log (expLoss z (gdExp z η t)) := by
    have h := Real.log_le_log hR (expLoss_le_exp_neg_margin z (gdExp z η t))
    rw [Real.log_exp] at h
    linarith
  -- the loss is between `γ² / (5 t)` and `4 / (η γ² t)`
  have h6 : Real.log (η * margin z u₀ ^ 2) + Real.log (t : ℝ)
      + Real.log (expLoss z (gdExp z η t)) ≤ Real.log 4 := by
    have hc := one_add_mul_expLoss_gdExp_le z hz hu₀ hγ hη hη1 t
    have hprod : η * margin z u₀ ^ 2 * (t : ℝ) * expLoss z (gdExp z η t) ≤ 4 := by
      nlinarith [hc, hR]
    have hpos : 0 < η * margin z u₀ ^ 2 * (t : ℝ) * expLoss z (gdExp z η t) :=
      mul_pos (mul_pos hηγ htR) hR
    have h := Real.log_le_log hpos hprod
    rw [Real.log_mul (mul_pos hηγ htR).ne' hR.ne', Real.log_mul hηγ.ne' htR.ne'] at h
    exact h
  have h7 : Real.log (margin z u₀ ^ 2)
      ≤ Real.log 5 + Real.log (t : ℝ) + Real.log (expLoss z (gdExp z η t)) := by
    have hl := m3l_0 z hz hsep η hη hη1 u₀ hu₀ t ht
    have h := Real.log_le_log hγ2 hl
    have h5t : (0 : ℝ) < 5 * (t : ℝ) := mul_pos (by norm_num) htR
    rw [Real.log_mul h5t.ne' hR.ne', Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) htR.ne'] at h
    exact h
  have h8 : Real.log (η * margin z u₀ ^ 2) ≤ Real.log (margin z u₀ ^ 2) :=
    Real.log_le_log hηγ (mul_le_of_le_one_left hγ2.le hη1)
  have h9 : Real.log (4 : ℝ) ≤ Real.log 5 :=
    Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 5)
  exact growth_of_bounds hγ hη h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- **M3l.1 is proved.** -/
theorem m3l_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3l_1 z :=
  fun hz hsep _ hη hη1 _ hu₀ _ ht => (growth_gdExp z hz hsep hη hη1 hu₀ ht).1

/-- **M3l.2 is proved.** -/
theorem m3l_2 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3l_2 z :=
  fun hz hsep _ hη hη1 _ hu₀ _ ht => (growth_gdExp z hz hsep hη hη1 hu₀ ht).2

end ImplicitBias
