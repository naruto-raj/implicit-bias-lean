/-
# M3l applied to concrete data

The five statements of M3l applied to the two samples and the certificate of
`ImplicitBias/M3j/NonVacuity.lean` (`z 0 = (-1, 0)`, `z 1 = (0, -1)`, `u = (1, 1)/√2`,
weights `(1/√2, 1/√2)`, `κ = 1`), with `η = 1`. The hypotheses are checked in
`ImplicitBias/M3l/NonVacuity.lean`.
-/
import ImplicitBias.M3l.NonVacuity
import ImplicitBias.M3l.Remainder

namespace ImplicitBias.NonVacuityM3l

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3d ImplicitBias.NonVacuityM3g
  ImplicitBias.NonVacuityM3j

/-- **M3l.0 on the example.** -/
theorem loss_lower (t : ℕ) (ht : 1 ≤ t) :
    margin z uc ^ 2 ≤ 5 * (t : ℝ) * expLoss z (gdExp z (1 : ℝ) t) :=
  m3l_0 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir t ht

/-- **M3l.1 on the example.** -/
theorem inner_growth (t : ℕ) (ht : 1 ≤ t) :
    margin z uc ^ 2 * |margin z uc * inner ℝ (gdExp z (1 : ℝ) t) uc - Real.log (t : ℝ)|
      ≤ margin z uc ^ 2
          * (Real.log ((2 : ℕ) : ℝ) + Real.log 5 - Real.log ((1 : ℝ) * margin z uc ^ 2))
        + 3 * 1 :=
  m3l_1 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir t ht

/-- **M3l.2 on the example.** -/
theorem norm_growth (t : ℕ) (ht : 1 ≤ t) :
    margin z uc ^ 2 * |margin z uc * ‖gdExp z (1 : ℝ) t‖ - Real.log (t : ℝ)|
      ≤ margin z uc ^ 2
          * (Real.log ((2 : ℕ) : ℝ) + Real.log 5 - Real.log ((1 : ℝ) * margin z uc ^ 2))
        + 3 * 1 :=
  m3l_2 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir t ht

/-- **M3l.3 on the example**: `w t = ŵ log t + ρ t` with a bounded remainder, `κ = 1`. -/
theorem bounded_remainder (t : ℕ) (ht : 1 ≤ t) :
    1 * margin z uc ^ 2 * ‖margin z uc • gdExp z (1 : ℝ) t - Real.log (t : ℝ) • uc‖
      ≤ 1 * (margin z uc ^ 2
              * (Real.log ((2 : ℕ) : ℝ) + Real.log 5 - Real.log ((1 : ℝ) * margin z uc ^ 2))
            + 3 * 1)
        + 2 * (margin z uc ^ 2 * Real.log ((2 : ℕ) : ℝ) + 3 * 1) :=
  m3l_3 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir al 1 one_pos
    al_nonneg uc_rep al_slack kappa_one t ht

/-- **M3l.4 on the example**: `uc / margin` is the hard-margin SVM solution. -/
theorem svm_solution :
    (∀ i, 1 ≤ -inner ℝ ((margin z uc)⁻¹ • uc) (z i)) ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), (∀ i, 1 ≤ -inner ℝ w (z i))
        → ‖(margin z uc)⁻¹ • uc‖ ≤ ‖w‖ :=
  m3l_4 z separable_z uc uc_isMaxMarginDir

end ImplicitBias.NonVacuityM3l
