/-
# M3m proofs, part 2: samples that are not support vectors decay faster than `1 / t`

Paper plan: `docs/proof-M3m.md`, Steps 2 to 5 of M3m.2.

For a sample `i` that is not a support vector, `-⟪u₀, z i⟫ ≥ γ + δ` with one `δ > 0` for all
such samples. Writing `w = a u₀ + o` with `a = ⟪w, u₀⟫`:

    ⟪w, z i⟫ ≤ -(γ + δ) a + ‖o‖,    ‖o‖² ≤ 2 ‖w‖ (‖w‖ - a),    γ³ (‖w‖ - a) ≤ C.

With M3l.1 and M3l.2 (`γ a` and `γ ‖w‖` within `B / γ²` of `log t`) this gives
`⟪w t, z i⟫ ≤ -(1 + ε) log t + k` with `ε = δ / (2 γ)` and a constant `k`
(`exponent_bound`, a statement about real numbers), hence
`exp ⟪w t, z i⟫ ≤ exp k · (t ^ (1 + ε))⁻¹`.
-/
import ImplicitBias.M3l.Growth
import ImplicitBias.M3m.Static
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ImplicitBias

/-- If `c > 0` and `c * y ≤ 0` then `y ≤ 0`. -/
theorem nonpos_of_pos_mul_nonpos {c y : ℝ} (hc : 0 < c) (h : c * y ≤ 0) : y ≤ 0 := by
  by_contra hcon
  exact absurd (mul_pos hc (not_le.mp hcon)) (not_lt.mpr h)

/-- From `O² ≤ X²`, `0 ≤ X`: `O ≤ X`. -/
theorem le_of_sq_le_sq_of_nonneg {O X : ℝ} (hX : 0 ≤ X) (h : O ^ 2 ≤ X ^ 2) : O ≤ X := by
  by_contra hcon
  have h1 : X < O := not_le.mp hcon
  have h2 := mul_pos (sub_pos.mpr h1) (lt_of_le_of_lt hX h1)
  have h3 := mul_nonneg hX (sub_pos.mpr h1).le
  nlinarith [h2, h3, h]

/-- The arithmetic of Step 5 of M3m.2. The constants are tied by
`ε · 2γ = δ`, `b γ² = B`, `c γ⁴ = 2 C`, `d · 4ε = c`. -/
theorem exponent_bound {γ δ ε b c d B C a N O L x : ℝ} (hγ : 0 < γ) (hε0 : 0 < ε)
    (hε : ε * (2 * γ) = δ) (hb : b * γ ^ 2 = B) (hc : c * γ ^ 4 = 2 * C) (hd : d * (4 * ε) = c)
    (hx : x ≤ -(γ + δ) * a + O) (h1 : γ ^ 2 * (L - γ * a) ≤ B) (h2 : γ ^ 2 * (γ * N - L) ≤ B)
    (h3 : O ^ 2 ≤ 2 * N * (N - a)) (h4 : γ ^ 3 * (N - a) ≤ C) (haN : a ≤ N)
    (hLb : 0 ≤ L + b) (hd0 : 0 ≤ d) :
    x ≤ -(1 + ε) * L + ((1 + 3 * ε) * b + d) := by
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ 2
  have hγ4 : 0 < γ ^ 4 := pow_pos hγ 4
  -- `L - b ≤ γ a` and `γ N ≤ L + b`
  have s1 : L - b ≤ γ * a := by
    have h : γ ^ 2 * (L - b - γ * a) ≤ 0 := by nlinarith [h1, hb]
    have h' := nonpos_of_pos_mul_nonpos hγ2 h
    linarith
  have s2 : γ * N ≤ L + b := by
    have h : γ ^ 2 * (γ * N - (L + b)) ≤ 0 := by nlinarith [h2, hb]
    have h' := nonpos_of_pos_mul_nonpos hγ2 h
    linarith
  -- `O² ≤ c (L + b)`
  have hNa : 0 ≤ γ ^ 3 * (N - a) := mul_nonneg (pow_nonneg hγ.le 3) (sub_nonneg.mpr haN)
  have hprod : γ * N * (γ ^ 3 * (N - a)) ≤ (L + b) * C := mul_le_mul s2 h4 hNa hLb
  have t1 : γ ^ 4 * O ^ 2 ≤ γ ^ 4 * (2 * N * (N - a)) := mul_le_mul_of_nonneg_left h3 hγ4.le
  have hc' : (L + b) * (c * γ ^ 4) = (L + b) * (2 * C) := by rw [hc]
  have hOc : O ^ 2 ≤ c * (L + b) := by
    have h : γ ^ 4 * (O ^ 2 - c * (L + b)) ≤ 0 := by nlinarith [t1, hprod, hc']
    have h' := nonpos_of_pos_mul_nonpos hγ4 h
    linarith
  -- `O ≤ ε (L + b) + d`
  have hd' : c * (L + b) = d * (4 * ε) * (L + b) := by rw [hd]
  have hX : 0 ≤ ε * (L + b) + d := add_nonneg (mul_nonneg hε0.le hLb) hd0
  have hsq : O ^ 2 ≤ (ε * (L + b) + d) ^ 2 := by
    nlinarith [sq_nonneg (ε * (L + b) - d), hOc, hd']
  have hO : O ≤ ε * (L + b) + d := le_of_sq_le_sq_of_nonneg hX hsq
  -- `(γ + δ) a = (1 + 2ε) (γ a) ≥ (1 + 2ε) (L - b)`
  have hδa : δ * a = 2 * ε * (γ * a) := by
    rw [← hε]
    ring
  have hp := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + 2 * ε)
  nlinarith [hx, hδa, hp, hO]

/-- `exp (-(1 + ε) log t + k) = exp k · (t ^ (1 + ε))⁻¹` for `t > 0`. -/
theorem exp_neg_mul_log_add {t : ℝ} (ht : 0 < t) (ε k : ℝ) :
    Real.exp (-(1 + ε) * Real.log t + k) = Real.exp k * (t ^ (1 + ε))⁻¹ := by
  rw [Real.rpow_def_of_pos ht, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The samples that are not support vectors are beyond the margin by a uniform `δ > 0`. -/
theorem exists_gap (z : Fin n → V) (u₀ : V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ¬ IsSupportVector z u₀ i → margin z u₀ + δ ≤ -inner ℝ u₀ (z i) := by
  by_cases hne : ({i : Fin n | ¬ IsSupportVector z u₀ i} : Set (Fin n)).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Set.exists_min_image {i : Fin n | ¬ IsSupportVector z u₀ i}
      (fun i => -inner ℝ u₀ (z i)) (Set.toFinite _) hne
    have hj' : -inner ℝ u₀ (z j) ≠ margin z u₀ := hj
    have hlt : margin z u₀ < -inner ℝ u₀ (z j) :=
      lt_of_le_of_ne (margin_le z u₀ j) (Ne.symm hj')
    refine ⟨-inner ℝ u₀ (z j) - margin z u₀, sub_pos.mpr hlt, fun i hi => ?_⟩
    have h : -inner ℝ u₀ (z j) ≤ -inner ℝ u₀ (z i) := hmin i hi
    linarith
  · exact ⟨1, one_pos, fun i hi => absurd ⟨i, hi⟩ hne⟩

/-- `‖w - ⟪w, u₀⟫ u₀‖² ≤ 2 ‖w‖ (‖w‖ - ⟪w, u₀⟫)` for a unit vector `u₀`. -/
theorem norm_orth_sq_le {u₀ : V} (hunit : ‖u₀‖ = 1) (w : V) :
    ‖w - inner ℝ w u₀ • u₀‖ ^ 2 ≤ 2 * ‖w‖ * (‖w‖ - inner ℝ w u₀) := by
  have e : ‖w - inner ℝ w u₀ • u₀‖ ^ 2 = ‖w‖ ^ 2 - inner ℝ w u₀ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hunit, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [e]
  nlinarith [sq_nonneg (‖w‖ - inner ℝ w u₀)]

/-- For a sample that is not a support vector: `⟪w, z i⟫ ≤ -(γ + δ) ⟪w, u₀⟫ + ‖o‖`. -/
theorem inner_le_of_gap (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} {g : ℝ} {i : Fin n}
    (hi : g ≤ -inner ℝ u₀ (z i)) (w : V) (ha : 0 ≤ inner ℝ w u₀) :
    inner ℝ w (z i) ≤ -g * inner ℝ w u₀ + ‖w - inner ℝ w u₀ • u₀‖ := by
  have e : inner ℝ w (z i)
      = inner ℝ (w - inner ℝ w u₀ • u₀) (z i) + inner ℝ w u₀ * inner ℝ u₀ (z i) := by
    rw [inner_sub_left, real_inner_smul_left]
    ring
  have h1 := real_inner_le_norm (w - inner ℝ w u₀ • u₀) (z i)
  have h2 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg (w - inner ℝ w u₀ • u₀))
  have h3 := mul_le_mul_of_nonneg_left hi ha
  rw [e]
  nlinarith [h1, h2, h3]

/-- **Decay of the samples that are not support vectors.** There are `ε > 0` and `K ≥ 0` such
that `exp ⟪w t, z i⟫ ≤ K · (t ^ (1 + ε))⁻¹` for all `t ≥ 1` and all such `i`. -/
theorem exists_decay [FiniteDimensional ℝ V] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hsep : Separable z) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → ∀ i, ¬ IsSupportVector z u₀ i →
      Real.exp (inner ℝ (gdExp z η t) (z i)) ≤ K * (((t : ℝ)) ^ (1 + ε))⁻¹ := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hγ4 : 0 < margin z u₀ ^ 4 := pow_pos hγ 4
  obtain ⟨δ, hδ, hgap⟩ := exists_gap z u₀
  have h2γ : (2 * margin z u₀) ≠ 0 := (mul_pos two_pos hγ).ne'
  have hC : 0 ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := by
    have h1 := mul_nonneg (sq_nonneg (margin z u₀)) (Real.log_natCast_nonneg n)
    linarith
  -- the constants: `B` of M3l, `C` of M3i, and `ε`, `b`, `c`, `d`
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = margin z u₀ ^ 2
      * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := ⟨_, rfl⟩
  have hε0 : 0 < δ / (2 * margin z u₀) := div_pos hδ (mul_pos two_pos hγ)
  have hε : δ / (2 * margin z u₀) * (2 * margin z u₀) = δ := div_mul_cancel₀ δ h2γ
  have hb : B / margin z u₀ ^ 2 * margin z u₀ ^ 2 = B := div_mul_cancel₀ B hγ2.ne'
  have hc : 2 * C / margin z u₀ ^ 4 * margin z u₀ ^ 4 = 2 * C := div_mul_cancel₀ _ hγ4.ne'
  have h4ε : (4 * (δ / (2 * margin z u₀))) ≠ 0 := (mul_pos (by norm_num) hε0).ne'
  have hd : 2 * C / margin z u₀ ^ 4 / (4 * (δ / (2 * margin z u₀)))
      * (4 * (δ / (2 * margin z u₀))) = 2 * C / margin z u₀ ^ 4 := div_mul_cancel₀ _ h4ε
  have hC0 : 0 ≤ C := by rw [hCdef]; exact hC
  have hd0 : 0 ≤ 2 * C / margin z u₀ ^ 4 / (4 * (δ / (2 * margin z u₀))) :=
    div_nonneg (div_nonneg (mul_nonneg zero_le_two hC0) hγ4.le) (mul_nonneg (by norm_num) hε0.le)
  refine ⟨δ / (2 * margin z u₀),
    Real.exp ((1 + 3 * (δ / (2 * margin z u₀))) * (B / margin z u₀ ^ 2)
      + 2 * C / margin z u₀ ^ 4 / (4 * (δ / (2 * margin z u₀)))),
    hε0, (Real.exp_pos _).le, fun t ht i hi => ?_⟩
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hL : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht)
  have ha0 : 0 ≤ inner ℝ (gdExp z η t) u₀ := by
    rw [real_inner_comm]
    exact inner_gdExp_nonneg z hγ hη t
  have haN : inner ℝ (gdExp z η t) u₀ ≤ ‖gdExp z η t‖ := by
    have h := real_inner_le_norm (gdExp z η t) u₀
    rw [hu₀.1, mul_one] at h
    exact h
  -- the facts of M3l and M3i
  obtain ⟨g1, g2⟩ := growth_gdExp z hz hsep hη hη1 hu₀ ht
  rw [← hBdef] at g1 g2
  have hB0 : 0 ≤ B := le_trans (mul_nonneg hγ2.le (abs_nonneg _)) g1
  have h1 : margin z u₀ ^ 2
      * (Real.log (t : ℝ) - margin z u₀ * inner ℝ (gdExp z η t) u₀) ≤ B := by
    have h := mul_le_mul_of_nonneg_left
      (neg_abs_le (margin z u₀ * inner ℝ (gdExp z η t) u₀ - Real.log (t : ℝ))) hγ2.le
    nlinarith [h, g1]
  have h2 : margin z u₀ ^ 2 * (margin z u₀ * ‖gdExp z η t‖ - Real.log (t : ℝ)) ≤ B := by
    have h := mul_le_mul_of_nonneg_left
      (le_abs_self (margin z u₀ * ‖gdExp z η t‖ - Real.log (t : ℝ))) hγ2.le
    linarith
  have h3 := norm_orth_sq_le hu₀.1 (gdExp z η t)
  have h4 : margin z u₀ ^ 3 * (‖gdExp z η t‖ - inner ℝ (gdExp z η t) u₀) ≤ C := by
    have hm := margin_le_mul_inner z hsep hu₀ (gdExp z η t)
    have hgap' := margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t
    have hmm := mul_nonneg hγ2.le (sub_nonneg.mpr hm)
    rw [hCdef]
    nlinarith [hgap', hmm]
  have hx := inner_le_of_gap z hz (hgap i hi) (gdExp z η t) ha0
  have hLb : 0 ≤ Real.log (t : ℝ) + B / margin z u₀ ^ 2 := add_nonneg hL (div_nonneg hB0 hγ2.le)
  have key := exponent_bound hγ hε0 hε hb hc hd hx h1 h2 h3 h4 haN hLb hd0
  have hexp := Real.exp_le_exp.mpr key
  rw [exp_neg_mul_log_add htR] at hexp
  exact hexp

end ImplicitBias
