/-
# M3m applied to concrete data

M3m.0, M3m.2 and M3m.3 applied to the data of `ImplicitBias/M3m/NonVacuity.lean`
(`y 0 = (-1/2, 0)`, `y 1 = (-4/5, 3/5)`, direction `(1, 0)`, weights `(2, 0)`), with `η = 1`.
On this data the `κ` hypothesis of M3j and M3l.3 fails (`strong_kappa_fails`), so the bounded
remainder below is not a consequence of M3l.3.
-/
import ImplicitBias.M3m.NonVacuity
import ImplicitBias.M3m.Main

namespace ImplicitBias.NonVacuityM3m

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3j

/-- **M3m.0 on the example**: a constant `κ > 0` on the span of the support vectors. -/
theorem exists_kappa :
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : EuclideanSpace ℝ (Fin 2), InSupportSpan y ud v →
      κ * ‖v‖ ≤ ∑ i, ad i * |inner ℝ v (y i)| :=
  m3m_0 y ud ad ad_nonneg ad_pos_on_support

/-- **M3m.2 on the example**: the part of `w t` orthogonal to the support vector is bounded. -/
theorem orth_part_bounded :
    ∃ D : ℝ, ∀ (t : ℕ) (p q : EuclideanSpace ℝ (Fin 2)), InSupportSpan y ud p →
      OrthToSupport y ud q → gdExp y (1 : ℝ) t = p + q → ‖q‖ ≤ D :=
  m3m_2 y norm_y_le separable_y (1 : ℝ) one_pos (le_refl 1) ud ud_isMaxMarginDir

/-- **M3m.3 on the example**: `w t = ŵ log t + ρ t` with a bounded remainder, on data where
the hypothesis of M3l.3 fails. -/
theorem bounded_remainder :
    ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
      ‖margin y ud • gdExp y (1 : ℝ) t - Real.log (t : ℝ) • ud‖ ≤ D :=
  m3m_3 y norm_y_le separable_y (1 : ℝ) one_pos (le_refl 1) ud ud_isMaxMarginDir ad ad_nonneg
    ud_rep ad_slack ad_pos_on_support

end ImplicitBias.NonVacuityM3m
