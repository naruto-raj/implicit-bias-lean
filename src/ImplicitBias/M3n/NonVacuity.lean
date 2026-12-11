/-
# M3n: the hypotheses hold in a case no earlier milestone covers (non-vacuity witness)

Data `y`, direction `ud` and weights `ad` of `ImplicitBias/M3m/NonVacuity.lean`. Logistic
loss, starting point `w₀ = ud ≠ 0`, step `η = 2 > 1`, and `L = 1`.

* the hypotheses of M3n.4 hold (`m3n_hypotheses_satisfiable`);
* the loss tends to zero along this iteration, by M3f.0 (`loss_tendsto_zero`), so the
  `Tendsto` hypothesis of M3n.1 to M3n.3 is satisfiable too;
* M3l and M3m are about the exponential loss from `0` with `η ≤ 1`; here the loss is
  logistic, `w₀ ≠ 0` and `η > 1`.
-/
import ImplicitBias.Spec.M3n
import ImplicitBias.M3m.NonVacuity
import ImplicitBias.M3f.Sharp

open Filter Topology

namespace ImplicitBias.NonVacuityM3n

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3m

/-- `L = 1` is valid for the data `y`. -/
theorem quad_y (v : EuclideanSpace ℝ (Fin 2)) :
    ((2 : ℕ) : ℝ)⁻¹ * ∑ i, inner ℝ v (y i) ^ 2 ≤ 1 * ‖v‖ ^ 2 := by
  have h := m3f_2 y 1 norm_y_le v
  rw [one_pow] at h
  exact h

/-- The starting point is not `0`. -/
theorem ud_ne_zero : ud ≠ 0 := by
  intro h
  have h1 := norm_ud
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- **The hypotheses of M3n.4 hold** for `y`, `L = 1`, `w₀ = ud`, `η = 2`, `ud`, `ad`; the
starting point is not `0` and the step is larger than `1`. -/
theorem m3n_hypotheses_satisfiable :
    (∀ i, ‖y i‖ ≤ 1) ∧ Separable y
      ∧ (∀ v : EuclideanSpace ℝ (Fin 2),
          ((2 : ℕ) : ℝ)⁻¹ * ∑ i, inner ℝ v (y i) ^ 2 ≤ 1 * ‖v‖ ^ 2)
      ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) * 1 < 8 ∧ IsMaxMarginDir y ud
      ∧ (∀ i, 0 ≤ ad i) ∧ ud = -∑ i, ad i • y i
      ∧ (∀ i, ad i * (-inner ℝ ud (y i) - margin y ud) = 0)
      ∧ (∀ i, IsSupportVector y ud i → 0 < ad i)
      ∧ ud ≠ 0 ∧ (1 : ℝ) < 2 :=
  ⟨norm_y_le, separable_y, quad_y, by norm_num, by norm_num, ud_isMaxMarginDir, ad_nonneg,
    ud_rep, ad_slack, ad_pos_on_support, ud_ne_zero, by norm_num⟩

/-- **The loss tends to zero** along this iteration (M3f.0), so the `Tendsto` hypothesis of
M3n.1 to M3n.3 is satisfiable for the logistic loss with `w₀ ≠ 0` and `η > 1`. -/
theorem loss_tendsto_zero :
    Tendsto (fun t => logisticLoss y (gdLogisticFrom y 2 ud t)) atTop (𝓝 0) :=
  m3f_0 y 1 quad_y separable_y ud 2 (by norm_num) (by norm_num)

end ImplicitBias.NonVacuityM3n
