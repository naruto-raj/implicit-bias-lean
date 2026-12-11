/-
# M3n proofs, part 2: the loss is of exact order `1 / t` (M3n.1)

Fix a loss in the class `IsTailLoss`, data with `‖z i‖ ≤ 1`, a step `η > 0`. Write `R w` for
`genLoss φ z w`.

* restart (`exists_restart`): if the loss tends to zero along gradient descent, there is a
  step `T` at which the three conditions of M3g hold and `n R < a`;
* from a point `w₁` where the three conditions hold:
  - upper rate (`upper_rate_gdGenFrom`): `(η γ² / 9) k R_k ≤ 1`, from the descent
    inequality of M3g;
  - one step backwards (`genLoss_le_step`): `R w ≤ R w' + 4 (1 + K) η R w · R w'` for
    `w' = w - η G w`, from the smoothness condition of the class applied at `w'`;
  - lower rate (`lower_rate_gdGenFrom`): `1 ≤ (1 / R w₁ + 4 (1 + K) η k) R_k`;
* a sequence bounded from some step on is bounded (`exists_bound_of_eventually`).
-/
import ImplicitBias.Spec.M3n
import ImplicitBias.M3a.Descent
import ImplicitBias.M3g.Descent
import ImplicitBias.M3h.Direction

open Filter Topology

namespace ImplicitBias

/-! ### Facts about real numbers and sequences -/

/-- One step of the induction for the lower rate. -/
theorem lower_step {A b R R' : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hR : 0 < R)
    (ih : 1 ≤ A * R) (h : R ≤ R' + b * R * R') : 1 ≤ (A + b) * R' := by
  have hbR : 0 ≤ b * R := mul_nonneg hb hR.le
  have h1 : 0 < 1 + b * R := by linarith
  have h3 := mul_le_mul_of_nonneg_left h (add_nonneg hA hb)
  have h2 : (1 + b * R) * 1 ≤ (1 + b * R) * ((A + b) * R') := by
    nlinarith [h3, ih, hbR]
  exact le_of_mul_le_mul_left h2 h1

/-- A sequence that is bounded from some step on is bounded. -/
theorem exists_bound_of_eventually (f : ℕ → ℝ) (T : ℕ) (D : ℝ)
    (h : ∀ t, T ≤ t → f t ≤ D) : ∃ D' : ℝ, ∀ t, f t ≤ D' := by
  induction T generalizing D with
  | zero => exact ⟨D, fun t => h t (Nat.zero_le t)⟩
  | succ T ih =>
    refine ih (max D (f T)) fun t ht => ?_
    rcases Nat.eq_or_lt_of_le ht with e | hlt
    · rw [← e]
      exact le_max_right _ _
    · exact le_trans (h t (Nat.succ_le_of_lt hlt)) (le_max_left _ _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-! ### Restart -/

/-- If the loss tends to zero along gradient descent, there is a step at which the three
conditions of M3g hold and `n R < a`. -/
theorem exists_restart [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) {η : ℝ}
    (hη : 0 < η) {w₀ : V}
    (htend : Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0)) :
    ∃ T : ℕ, 2 * c * (n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ T) ≤ 1
      ∧ 2 * η * genLoss φ z (gdGenFrom φ' z η w₀ T) ≤ 1
      ∧ 8 * K * η * genLoss φ z (gdGenFrom φ' z η w₀ T) ≤ 3
      ∧ (n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ T) < a := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hA : 0 ≤ 2 * c * (n : ℝ) := mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn
  have hB : 0 ≤ 2 * η := by linarith
  have hC : 0 ≤ 8 * K * η := mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) hη.le
  have hS : 0 < 2 * c * (n : ℝ) + 2 * η + 8 * K * η := by linarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend
    (min (1 / (2 * c * (n : ℝ) + 2 * η + 8 * K * η)) (a / (n : ℝ)))
    (lt_min (div_pos one_pos hS) (div_pos h.a_pos hnpos))
  have h1 := hT T (le_refl T)
  rw [Real.dist_eq, sub_zero] at h1
  have h2 := lt_of_le_of_lt (le_abs_self _) h1
  have h3 := (lt_div_iff₀ hS).mp (lt_of_lt_of_le h2 (min_le_left _ _))
  have h4 := (lt_div_iff₀ hnpos).mp (lt_of_lt_of_le h2 (min_le_right _ _))
  obtain ⟨hc, h2', hK⟩ := three_le_of_lt hA hB hC
    (genLoss_pos h z (gdGenFrom φ' z η w₀ T)).le h3
  exact ⟨T, hc, h2', hK, by linarith⟩

/-! ### Upper rate -/

/-- From a point where the three conditions hold: `(η γ² / 9) k R_k ≤ 1`. -/
theorem upper_rate_gdGenFrom [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₁ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₁ ≤ 1) (h2 : 2 * η * genLoss φ z w₁ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₁ ≤ 3) (k : ℕ) :
    η * margin z u₀ ^ 2 / 9 * (k : ℝ) * genLoss φ z (gdGenFrom φ' z η w₁ k) ≤ 1 := by
  have hγ1 := margin_le_one z hz hu₀
  have hκ : 0 ≤ η * margin z u₀ ^ 2 / 9 :=
    div_nonneg (mul_nonneg hη.le (sq_nonneg _)) (by norm_num)
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_mul]
    exact zero_le_one
  | succ k ih =>
    have hle := genLoss_gdGenFrom_le h z hz hη hc h2 hK k
    have hR0 := (genLoss_pos h z (gdGenFrom φ' z η w₁ k)).le
    have h2' := mul_le_of_le_start (mul_nonneg (by norm_num) hη.le) hle h2
    have hηR : 0 ≤ η * genLoss φ z (gdGenFrom φ' z η w₁ k) := mul_nonneg hη.le hR0
    have hγ2 : margin z u₀ ^ 2 ≤ 1 := by nlinarith
    have hcR : η * margin z u₀ ^ 2 / 9 * genLoss φ z (gdGenFrom φ' z η w₁ k) ≤ 1 := by
      nlinarith [mul_nonneg hηR (sub_nonneg.mpr hγ2)]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hstep := rate_step (mul_nonneg hκ hk) hκ hcR ih
      (genLoss_gdGenFrom_succ_le h z hz hu₀ hγ hη hc h2 hK k)
    have hcast : η * margin z u₀ ^ 2 / 9 * ((k + 1 : ℕ) : ℝ)
        = η * margin z u₀ ^ 2 / 9 * (k : ℝ) + η * margin z u₀ ^ 2 / 9 := by
      push_cast
      ring
    rw [hcast]
    exact hstep

/-! ### Lower rate -/

/-- **One step backwards.** If `2 c n R ≤ 1` at `w` and at `w' = w - η G w`, and
`2 η R w ≤ 1`, then `R w ≤ R w' + 4 (1 + K) η R w · R w'`. -/
theorem genLoss_le_step [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) (h2 : 2 * η * genLoss φ z w ≤ 1)
    (hc' : 2 * c * (n : ℝ) * genLoss φ z (w - η • gradGenLoss φ' z w) ≤ 1) :
    genLoss φ z w
      ≤ genLoss φ z (w - η • gradGenLoss φ' z w)
        + 4 * (1 + K) * η * genLoss φ z w * genLoss φ z (w - η • gradGenLoss φ' z w) := by
  have hG := norm_gradGenLoss_le h z hz w
  have hQ := genLoss_deriv_le h z w hc
  have hG' := norm_gradGenLoss_le h z hz (w - η • gradGenLoss φ' z w)
  have hQ' := genLoss_deriv_le h z (w - η • gradGenLoss φ' z w) hc'
  have hvn : ‖η • gradGenLoss φ' z w‖ = η * ‖gradGenLoss φ' z w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hx0 : 0 ≤ ‖η • gradGenLoss φ' z w‖ := norm_nonneg _
  have hx1 : ‖η • gradGenLoss φ' z w‖ ≤ 2 * η * genLoss φ z w := by
    rw [hvn]
    have hm := mul_le_mul_of_nonneg_left (le_trans hG hQ) hη.le
    linarith
  have hv : ‖η • gradGenLoss φ' z w‖ ≤ 1 := le_trans hx1 h2
  have hs := genLoss_add_le h z hz (w - η • gradGenLoss φ' z w) (η • gradGenLoss φ' z w) hv
  rw [sub_add_cancel] at hs
  have hin := real_inner_le_norm (gradGenLoss φ' z (w - η • gradGenLoss φ' z w))
    (η • gradGenLoss φ' z w)
  have hq0 : 0 ≤ genLoss φ' z (w - η • gradGenLoss φ' z w) :=
    le_trans (norm_nonneg _) hG'
  have t1 := mul_le_mul_of_nonneg_right hG' hx0
  have hsq : ‖η • gradGenLoss φ' z w‖ ^ 2 ≤ ‖η • gradGenLoss φ' z w‖ := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hv)]
  have t2 := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg h.K_nonneg hq0)
  have t3 : ‖η • gradGenLoss φ' z w‖ * genLoss φ' z (w - η • gradGenLoss φ' z w)
      ≤ 2 * η * genLoss φ z w * (2 * genLoss φ z (w - η • gradGenLoss φ' z w)) :=
    mul_le_mul hx1 hQ' hq0 (le_trans hx0 hx1)
  have t4 := mul_le_mul_of_nonneg_left t3 (add_nonneg zero_le_one h.K_nonneg)
  nlinarith [hs, hin, t1, t2, t4]

/-- From a point where the three conditions hold:
`1 ≤ (1 / R w₁ + 4 (1 + K) η k) R_k`. -/
theorem lower_rate_gdGenFrom [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) {w₁ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₁ ≤ 1) (h2 : 2 * η * genLoss φ z w₁ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₁ ≤ 3) (k : ℕ) :
    1 ≤ ((genLoss φ z w₁)⁻¹ + 4 * (1 + K) * η * (k : ℝ))
          * genLoss φ z (gdGenFrom φ' z η w₁ k) := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb : 0 ≤ 4 * (1 + K) * η :=
    mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one h.K_nonneg)) hη.le
  have hR1 := genLoss_pos h z w₁
  induction k with
  | zero =>
    exact le_of_eq
      (by rw [Nat.cast_zero, mul_zero, add_zero, gdGenFrom_zero, inv_mul_cancel₀ hR1.ne'])
  | succ k ih =>
    have hle := genLoss_gdGenFrom_le h z hz hη hc h2 hK k
    have hle' := genLoss_gdGenFrom_le h z hz hη hc h2 hK (k + 1)
    have hm : 0 ≤ 2 * c * (n : ℝ) := mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn
    have hck := mul_le_of_le_start hm hle hc
    have h2k := mul_le_of_le_start (mul_nonneg (by norm_num) hη.le) hle h2
    have hck' := mul_le_of_le_start hm hle' hc
    rw [gdGenFrom_succ] at hck'
    have hstep := genLoss_le_step h z hz hη (gdGenFrom φ' z η w₁ k) hck h2k hck'
    rw [← gdGenFrom_succ] at hstep
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hA : 0 ≤ (genLoss φ z w₁)⁻¹ + 4 * (1 + K) * η * (k : ℝ) :=
      add_nonneg (inv_nonneg.mpr hR1.le) (mul_nonneg hb hk)
    have hres := lower_step hA hb (genLoss_pos h z (gdGenFrom φ' z η w₁ k)) ih hstep
    have hcast : (genLoss φ z w₁)⁻¹ + 4 * (1 + K) * η * ((k + 1 : ℕ) : ℝ)
        = (genLoss φ z w₁)⁻¹ + 4 * (1 + K) * η * (k : ℝ) + 4 * (1 + K) * η := by
      push_cast
      ring
    rw [hcast]
    exact hres

/-! ### M3n.1 -/

/-- **M3n.1 is proved.** -/
theorem m3n_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_1 z :=
  fun φ φ' a c K h hz hsep w₀ η hη htend => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    obtain ⟨T, hc, h2, hK, _⟩ := exists_restart h z hη htend
    have hκ : 0 < η * margin z u₀ ^ 2 / 9 :=
      div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num)
    have hb : 0 < 4 * (1 + K) * η :=
      mul_pos (mul_pos (by norm_num) (by linarith [h.K_nonneg])) hη
    have hTc : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    -- upper bound from step `T` on
    have hup : ∀ t, T ≤ t → (t : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t)
        ≤ (T : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ T) + 1 / (η * margin z u₀ ^ 2 / 9) := by
      intro t ht
      have e : t - T + T = t := Nat.sub_add_cancel ht
      have hu := upper_rate_gdGenFrom h z hz hu₀ hγ hη hc h2 hK (t - T)
      have hle := genLoss_gdGenFrom_le h z hz hη hc h2 hK (t - T)
      rw [gdGenFrom_add', e] at hu hle
      have hR := (genLoss_pos h z (gdGenFrom φ' z η w₀ t)).le
      have hk : ((t - T : ℕ) : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t)
          ≤ 1 / (η * margin z u₀ ^ 2 / 9) := by
        rw [le_div_iff₀ hκ]
        linarith
      have hcast : (t : ℝ) = ((t - T : ℕ) : ℝ) + (T : ℝ) := by
        rw [← Nat.cast_add, e]
      have hT' := mul_le_mul_of_nonneg_left hle hTc
      rw [hcast]
      linarith
    -- lower bound from step `T` on
    have hlow : ∀ t, T ≤ t →
        (genLoss φ z (gdGenFrom φ' z η w₀ t))⁻¹ - 4 * (1 + K) * η * (t : ℝ)
          ≤ (genLoss φ z (gdGenFrom φ' z η w₀ T))⁻¹ := by
      intro t ht
      have e : t - T + T = t := Nat.sub_add_cancel ht
      have hl := lower_rate_gdGenFrom h z hz hη hc h2 hK (t - T)
      rw [gdGenFrom_add', e] at hl
      have hR := genLoss_pos h z (gdGenFrom φ' z η w₀ t)
      have hinv := (inv_le_iff_one_le_mul₀ hR).mpr hl
      have hcast : ((t - T : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.sub_le t T)
      have hm := mul_le_mul_of_nonneg_left hcast hb.le
      linarith
    obtain ⟨c₂, hc₂⟩ := exists_bound_of_eventually _ T _ hup
    obtain ⟨d, hd⟩ := exists_bound_of_eventually _ T _ hlow
    have hD : 0 < max d 0 + 4 * (1 + K) * η := by
      have := le_max_right d 0
      linarith
    refine ⟨(max d 0 + 4 * (1 + K) * η)⁻¹, c₂, inv_pos.mpr hD, fun t ht => ⟨?_, hc₂ t⟩⟩
    have hR := genLoss_pos h z (gdGenFrom φ' z η w₀ t)
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h1 : (genLoss φ z (gdGenFrom φ' z η w₀ t))⁻¹ - 4 * (1 + K) * η * (t : ℝ) ≤ d :=
      hd t
    have h3 : (genLoss φ z (gdGenFrom φ' z η w₀ t))⁻¹
        ≤ (max d 0 + 4 * (1 + K) * η) * (t : ℝ) := by
      have hmx := le_max_left d 0
      have hmx0 := le_max_right d 0
      nlinarith [mul_nonneg hmx0 (sub_nonneg.mpr ht1)]
    have h4 := (inv_le_iff_one_le_mul₀ hR).mp h3
    rw [inv_le_iff_one_le_mul₀ hD]
    linarith

end ImplicitBias
