/-
# M3l: the hypotheses hold on concrete data (non-vacuity witness)

The two samples and the certificate of `ImplicitBias/M3j/NonVacuity.lean`:

    z 0 = (-1, 0),  z 1 = (0, -1),  u = s • (1, 1),  α = (s, s),  κ = 1,  s = 1/√2.

The hypotheses of M3l.3 are those of M3j.2 (the last one being `1 ≤ t`), and M3l.0 to M3l.2
use a subset of them. So the hypotheses of every statement of M3l that concerns gradient
descent hold for these data with `η = 1` and `t = 1`. M3l.4 only assumes separability and a
max-margin direction, which are part of the list.
-/
import ImplicitBias.Spec.M3l
import ImplicitBias.M3j.NonVacuity

namespace ImplicitBias.NonVacuityM3l

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3d ImplicitBias.NonVacuityM3g
  ImplicitBias.NonVacuityM3j

/-- The hypotheses of M3l.0 to M3l.3 hold for `z`, `uc`, `al`, `κ = 1`, `η = 1`, `t = 1`. -/
theorem m3l_hypotheses_satisfiable :
    (∀ i, ‖z i‖ ≤ 1) ∧ Separable z ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ IsMaxMarginDir z uc
      ∧ (0 : ℝ) < 1 ∧ (∀ i, 0 ≤ al i) ∧ uc = -∑ i, al i • z i
      ∧ (∀ i, al i * (-inner ℝ uc (z i) - margin z uc) = 0)
      ∧ (∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v uc = 0
          → 1 * ‖v‖ ≤ ∑ i, al i * |inner ℝ v (z i)|)
      ∧ (1 : ℕ) ≤ 1 :=
  ⟨norm_z_le, separable_z, one_pos, le_refl 1, uc_isMaxMarginDir, one_pos, al_nonneg, uc_rep,
    al_slack, kappa_one, le_refl 1⟩

end ImplicitBias.NonVacuityM3l
