/-
# M3k on concrete data (non-vacuity witness)

The two samples and the certificate of `ImplicitBias/M3j/NonVacuity.lean`:

    z 0 = (-1, 0),  z 1 = (0, -1),  u = s • (1, 1),  α = (s, s),  s = 1/√2.

* The hypotheses of M3k.0 hold (`z` is separable and `u` is the max-margin direction), and
  its conclusion is realised by the explicit weights `α = (s, s)`.
* M3k.1 on these weights: `(s + s) · s = 1`.
* The corollary `direction_rate_of_cert` applies with `κ = 1` and `η = 1`.
-/
import ImplicitBias.M3j.NonVacuity
import ImplicitBias.M3k.Corollary

namespace ImplicitBias.NonVacuityM3k

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3d ImplicitBias.NonVacuityM3g
  ImplicitBias.NonVacuityM3j

/-- **M3k.0 on the example**: its hypotheses hold, so a certificate exists. -/
theorem exists_cert :
    ∃ α : Fin 2 → ℝ, (∀ i, 0 ≤ α i) ∧ uc = -∑ i, α i • z i ∧
      ∀ i, α i * (-inner ℝ uc (z i) - margin z uc) = 0 :=
  m3k_0 z separable_z uc uc_isMaxMarginDir

/-- The conclusion of M3k.0 is realised by the explicit weights `α = (s, s)`. -/
theorem explicit_cert :
    ∃ α : Fin 2 → ℝ, (∀ i, 0 ≤ α i) ∧ uc = -∑ i, α i • z i ∧
      ∀ i, α i * (-inner ℝ uc (z i) - margin z uc) = 0 :=
  ⟨al, al_nonneg, uc_rep, al_slack⟩

/-- **M3k.1 on the example.** -/
theorem sum_al_mul_margin : (∑ i, al i) * margin z uc = 1 :=
  m3k_1 z uc al norm_uc uc_rep al_slack

/-- **The corollary on the example**: `κ = 1`, `η = 1`, no weight sum on the right. -/
theorem direction_rate (t : ℕ) (ht : 1 ≤ t) :
    1 * margin z uc ^ 3 * Real.log (1 + (1 : ℝ) * margin z uc ^ 2 / 4 * (t : ℝ))
        * ‖(‖gdExp z (1 : ℝ) t‖)⁻¹ • gdExp z (1 : ℝ) t - uc‖
      ≤ 4 * (margin z uc ^ 2 * Real.log ((2 : ℕ) : ℝ) + 3 * 1) :=
  direction_rate_of_cert z norm_z_le separable_z (η := 1) one_pos (le_refl 1)
    uc_isMaxMarginDir (κ := 1) one_pos al_nonneg uc_rep al_slack kappa_one t ht

end ImplicitBias.NonVacuityM3k
