/-
# M3q proofs, part 7: every sample's error term is `O(t^{-(1+θ)} + 1/(t log² t))`

`sig` is the value `⟪w t, z i⟫` would have with a zero remainder; `eTerm` is the bound of
`sample_term_le`. By the three cases of Step B (positive weight, degenerate support vector,
not a support vector) each `eTerm` is at most a constant times `Fb θ t`.
-/
import ImplicitBias.M3q.Step

set_option maxHeartbeats 200000

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `⟪w t, z i⟫` for a zero remainder. -/
noncomputable def sig (z : Fin n → V) (u₀ wt v : V) (a γ : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  Real.log t / (a * γ) * inner ℝ u₀ (z i) + inner ℝ wt (z i)
    + 2 * Real.log (Real.log t) / a * inner ℝ v (z i)

/-- The bound of `sample_term_le`. -/
noncomputable def eTerm (α : Fin n → ℝ) (c a μp μm σ : ℝ) (i : Fin n) : ℝ :=
  if posInd α i = 1 then c * Real.exp (a * σ)
      * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a
    else 2 * c * Real.exp (a * σ) / a

/-- The summable profile. -/
noncomputable def Fb (θ t : ℝ) : ℝ :=
  Real.exp (-((1 + θ) * Real.log t)) + 1 / (t * Real.log t ^ 2)

theorem Fb_nonneg (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Fb θ t := by
  unfold Fb; positivity

omit [NeZero n] in
theorem posInd_eq_one {α : Fin n → ℝ} {i : Fin n} : posInd α i = 1 ↔ 0 < α i := by
  unfold posInd; split_ifs with h <;> simp [h]

/-- `2 K log log t ≤ θ log t + C` for `t ≥ 3`. -/
theorem exists_loglog_le {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ t → 2 * K * Real.log (Real.log t) ≤ θ * Real.log t + C := by
  set ε := θ / (2 * K + 1) with hε
  have hε0 : 0 < ε := div_pos hθ (by linarith)
  refine ⟨2 * K * |Real.log ε + 1|, fun t ht => ?_⟩
  have hl := one_lt_log_of_three_le ht
  have h1 := log_le_lin hε0 (by linarith : 0 < Real.log t)
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * K)
  have h3 : 2 * K * ε ≤ θ := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ Real.log t)
  have h5 : -(Real.log ε + 1) ≤ |Real.log ε + 1| := neg_le_abs _
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * K)
  nlinarith

/-- **Each sample's error term is `O(Fb θ t)`.** -/
theorem exists_eTerm_le (z : Fin n → V) {u₀ wt v : V} {α : Fin n → ℝ} {a c μp μm γ δ θ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hγ : 0 < γ) (hγdef : γ = margin z u₀) (hδ : 0 < δ)
    (hgap : ∀ i, ¬ IsSupportVector z u₀ i → margin z u₀ + δ ≤ -inner ℝ u₀ (z i))
    (hθp : θ ≤ μp / a) (hθm : θ ≤ 2 * μm / a) (hθd : θ ≤ δ / (2 * γ))
    (hα : ∀ i, 0 ≤ α i) (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0)
    (hvd : ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) (i : Fin n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 3 ≤ t →
      eTerm α c a μp μm (sig z u₀ wt v a γ i t) i ≤ B * Fb θ t := by
  set ω := inner ℝ wt (z i) with hω
  have hga : a * γ ≠ 0 := (mul_pos ha hγ).ne'
  by_cases hpos : 0 < α i
  · -- positive weight: a support vector with `⟪v, z i⟫ = 0`
    have hsv : inner ℝ u₀ (z i) = -γ := by
      have h1 := hsl i
      have h2 : -inner ℝ u₀ (z i) - margin z u₀ = 0 :=
        (mul_eq_zero.mp h1).resolve_left hpos.ne'
      rw [hγdef]; linarith
    refine ⟨c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)),
      by positivity, fun t ht => ?_⟩
    have hσ : sig z u₀ wt v a γ i t = -(Real.log t / a) + ω := by
      unfold sig
      rw [hsv, hvo i hpos, ← hω]
      field_simp
      ring
    unfold eTerm
    rw [ite_eq_left (posInd_eq_one.mpr hpos), hσ]
    have hb := bound_pos (ω := ω) ha hc.le hθp hθm (by linarith : (1 : ℝ) ≤ t)
    have hF : Real.exp (-((1 + θ) * Real.log t)) ≤ Fb θ t := by
      unfold Fb
      have : 0 ≤ 1 / (t * Real.log t ^ 2) := by
        have : 0 < t := by linarith
        positivity
      linarith
    have hB0 : 0 ≤ c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)) :=
      by positivity
    exact le_trans hb (mul_le_mul_of_nonneg_left hF hB0)
  · have hα0 : α i = 0 := le_antisymm (not_lt.mp hpos) (hα i)
    have hp0 : ¬ posInd α i = 1 := fun h => hpos (posInd_eq_one.mp h)
    by_cases hsv : IsSupportVector z u₀ i
    · -- a degenerate support vector
      refine ⟨2 * c * Real.exp (a * ω) / a, by positivity, fun t ht => ?_⟩
      have hl := one_lt_log_of_three_le ht
      have hlg : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hl.le
      have hu : inner ℝ u₀ (z i) = -γ := by
        have : -inner ℝ u₀ (z i) = margin z u₀ := hsv
        rw [hγdef]; linarith
      have hvz := hvd i hsv hα0
      have hσ : a * sig z u₀ wt v a γ i t
          ≤ -Real.log t + a * ω - 2 * Real.log (Real.log t) := by
        unfold sig
        rw [hu, ← hω]
        have e : a * (Real.log t / (a * γ) * -γ + ω
            + 2 * Real.log (Real.log t) / a * inner ℝ v (z i))
            = -Real.log t + a * ω + 2 * Real.log (Real.log t) * inner ℝ v (z i) := by
          field_simp
        rw [e]
        nlinarith
      unfold eTerm
      rw [ite_eq_right hp0]
      have hb := bound_deg ha hc.le (by linarith : (1 : ℝ) < t) hσ
      have hF : 1 / (t * Real.log t ^ 2) ≤ Fb θ t := by
        unfold Fb
        linarith [Real.exp_pos (-((1 + θ) * Real.log t))]
      exact le_trans hb (mul_le_mul_of_nonneg_left hF (by positivity))
    · -- not a support vector
      obtain ⟨K, hK⟩ := exists_loglog_le (K := ‖v‖ * ‖z i‖)
        (mul_nonneg (norm_nonneg v) (norm_nonneg (z i))) (by positivity : 0 < δ / (2 * γ))
      refine ⟨2 * c * Real.exp (a * ω + K) / a, by positivity, fun t ht => ?_⟩
      have hl := one_lt_log_of_three_le ht
      have hlg : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hl.le
      have hu : inner ℝ u₀ (z i) ≤ -(γ + δ) := by
        have := hgap i hsv
        rw [hγdef]; linarith
      have hvz : inner ℝ v (z i) ≤ ‖v‖ * ‖z i‖ := real_inner_le_norm v (z i)
      have hKt := hK t ht
      have hσ : a * sig z u₀ wt v a γ i t ≤ -((1 + θ) * Real.log t) + (a * ω + K) := by
        unfold sig
        rw [← hω]
        have e : a * (Real.log t / (a * γ) * inner ℝ u₀ (z i) + ω
            + 2 * Real.log (Real.log t) / a * inner ℝ v (z i))
            = Real.log t / γ * inner ℝ u₀ (z i) + a * ω
              + 2 * Real.log (Real.log t) * inner ℝ v (z i) := by
          field_simp
        rw [e]
        have h1 : Real.log t / γ * inner ℝ u₀ (z i) ≤ -((1 + δ / γ) * Real.log t) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hγ]
          have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ Real.log t)
          have e2 : -((1 + δ / γ) * Real.log t) * γ = Real.log t * -(γ + δ) := by
            field_simp
          linarith
        have h2 := mul_le_mul_of_nonneg_left hvz (by linarith : (0 : ℝ) ≤ 2 * Real.log (Real.log t))
        have h3 : θ * Real.log t ≤ δ / (2 * γ) * Real.log t :=
          mul_le_mul_of_nonneg_right hθd (by linarith)
        have e3 : (1 + δ / γ) * Real.log t = Real.log t + 2 * (δ / (2 * γ) * Real.log t) := by
          field_simp
        nlinarith
      unfold eTerm
      rw [ite_eq_right hp0]
      have hb := bound_exp ha hc.le hσ
      have hF : Real.exp (-((1 + θ) * Real.log t)) ≤ Fb θ t := by
        unfold Fb
        have : 0 ≤ 1 / (t * Real.log t ^ 2) := by
          have : 0 < t := by linarith
          positivity
        linarith
      exact le_trans hb (mul_le_mul_of_nonneg_left hF (by positivity))

end ImplicitBias
