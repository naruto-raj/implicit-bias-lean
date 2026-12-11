/-
# M3q proofs, part 5: real bounds for Step B (`docs/proof-M3q.md`)

* `dlog_le`, `inv_sub_dlog`: `log (t+1) - log t ≤ 1/t` and `0 ≤ 1/t - (log (t+1) - log t) ≤ 1/t²`;
* `log_le_lin`: `log L ≤ ε L - log ε - 1`, used to absorb `log log t` into a power of `t`;
* `bound_pos`, `bound_deg`, `bound_exp`: the per-sample error terms of `Terms.lean` are at most
  a constant times `t^{-(1+θ)}` or `1/(t log² t)`.
-/
import ImplicitBias.M3p.Series

namespace ImplicitBias

theorem dlog_le {t : ℝ} (ht : 0 < t) : Real.log (t + 1) - Real.log t ≤ 1 / t := by
  have h := log_sub_log_le ht (by linarith : 0 < t + 1)
  simpa using h

theorem inv_sub_dlog {t : ℝ} (ht : 0 < t) :
    0 ≤ 1 / t - (Real.log (t + 1) - Real.log t)
      ∧ 1 / t - (Real.log (t + 1) - Real.log t) ≤ 1 / t ^ 2 := by
  refine ⟨by linarith [dlog_le ht], ?_⟩
  have h := log_sub_log_le (by linarith : 0 < t + 1) ht
  have e : (t - (t + 1)) / (t + 1) = -(1 / (t + 1)) := by
    field_simp; ring
  rw [e] at h
  have h2 : 1 / t - 1 / (t + 1) ≤ 1 / t ^ 2 := by
    rw [div_sub_div _ _ ht.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- `log L ≤ ε L - log ε - 1` for `ε, L > 0`. -/
theorem log_le_lin {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    Real.log L ≤ ε * L - Real.log ε - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hε hL)
  rw [Real.log_mul hε.ne' hL.ne'] at h
  linarith

/-- For `t ≥ 1` and `p ≥ q`: `exp (-(p log t)) ≤ exp (-(q log t))`. -/
theorem exp_neg_mul_log_le {p q t : ℝ} (ht : 1 ≤ t) (hpq : q ≤ p) :
    Real.exp (-(p * Real.log t)) ≤ Real.exp (-(q * Real.log t)) :=
  Real.exp_le_exp.mpr (by nlinarith [Real.log_nonneg ht])

/-- The error term of a sample with positive weight. -/
theorem bound_pos {a c μp μm ω θ t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hθp : θ ≤ μp / a)
    (hθm : θ ≤ 2 * μm / a) (ht : 1 ≤ t) :
    c * Real.exp (a * (-(Real.log t / a) + ω))
        * (Real.exp (μp * (-(Real.log t / a) + ω))
          + Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))) / a
      ≤ c / a * (Real.exp ((a + μp) * ω) + Real.exp ((a + 2 * μm) * ω + 2 * μm / a))
        * Real.exp (-((1 + θ) * Real.log t)) := by
  have e1 : Real.exp (a * (-(Real.log t / a) + ω)) * Real.exp (μp * (-(Real.log t / a) + ω))
      = Real.exp ((a + μp) * ω) * Real.exp (-((1 + μp / a) * Real.log t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (a * (-(Real.log t / a) + ω))
        * Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))
      = Real.exp ((a + 2 * μm) * ω + 2 * μm / a)
        * Real.exp (-((1 + 2 * μm / a) * Real.log t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have h1 := exp_neg_mul_log_le ht (by linarith : 1 + θ ≤ 1 + μp / a)
  have h2 := exp_neg_mul_log_le ht (by linarith : 1 + θ ≤ 1 + 2 * μm / a)
  have hca : 0 ≤ c / a := div_nonneg hc ha.le
  have lhs : c * Real.exp (a * (-(Real.log t / a) + ω))
        * (Real.exp (μp * (-(Real.log t / a) + ω))
          + Real.exp (2 * μm * ((-(Real.log t / a) + ω) + 1 / a))) / a
      = c / a * (Real.exp ((a + μp) * ω) * Real.exp (-((1 + μp / a) * Real.log t))
        + Real.exp ((a + 2 * μm) * ω + 2 * μm / a)
          * Real.exp (-((1 + 2 * μm / a) * Real.log t))) := by
    rw [← e1, ← e2]; ring
  rw [lhs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hca
  have p1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((a + μp) * ω)).le
  have p2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((a + 2 * μm) * ω + 2 * μm / a)).le
  nlinarith

/-- The error term of a degenerate support vector. -/
theorem bound_deg {a c σ ω t : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (ht : 1 < t)
    (hσ : a * σ ≤ -Real.log t + a * ω - 2 * Real.log (Real.log t)) :
    2 * c * Real.exp (a * σ) / a
      ≤ 2 * c * Real.exp (a * ω) / a * (1 / (t * Real.log t ^ 2)) := by
  have hl : 0 < Real.log t := Real.log_pos ht
  have ht0 : 0 < t := by linarith
  have e : Real.exp (-Real.log t + a * ω - 2 * Real.log (Real.log t))
      = Real.exp (a * ω) * (1 / (t * Real.log t ^ 2)) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log ht0,
      show 2 * Real.log (Real.log t) = Real.log (Real.log t ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    field_simp
  have h := Real.exp_le_exp.mpr hσ
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * c / a)
  calc 2 * c * Real.exp (a * σ) / a = 2 * c / a * Real.exp (a * σ) := by ring
    _ ≤ 2 * c / a * (Real.exp (a * ω) * (1 / (t * Real.log t ^ 2))) := h2
    _ = _ := by ring

/-- The error term of a sample that is not a support vector. -/
theorem bound_exp {a c σ K θ t : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hσ : a * σ ≤ -((1 + θ) * Real.log t) + K) :
    2 * c * Real.exp (a * σ) / a ≤ 2 * c * Real.exp K / a * Real.exp (-((1 + θ) * Real.log t)) := by
  have h := Real.exp_le_exp.mpr hσ
  rw [Real.exp_add] at h
  have h2 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * c / a)
  calc 2 * c * Real.exp (a * σ) / a = 2 * c / a * Real.exp (a * σ) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end ImplicitBias
