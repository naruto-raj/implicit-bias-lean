/-
# M3b: the theorems apply to concrete data (non-vacuity witness)

M3b.1 and M3b.2 have the same hypotheses as M3a.2 and M3a.3, so the witness of
`ImplicitBias/M3a/NonVacuity.lean` serves again: two samples in `ℝ²`,

    z 0 = (-1, 0),    z 1 = (0, -1),

with step size `η = 1`. Here the proved theorems are applied to that data, so the conclusions of
M3b are exhibited on a real instance: the logistic loss along gradient descent tends to zero, the
iterates are nonzero after the first step, and their direction converges to a max-margin direction.
-/
import ImplicitBias.M3a.NonVacuity
import ImplicitBias.M3b.Direction

open Filter Topology

namespace ImplicitBias.NonVacuityM3b

open ImplicitBias.NonVacuityM3a

/-- **M3b.1 on the example.** With `η = 1`, the logistic loss along gradient descent on the data
`z` tends to zero. -/
theorem loss_tendsto_zero :
    Tendsto (fun t => logisticLoss z (gdLogistic z (1 : ℝ) t)) atTop (𝓝 0) :=
  m3b_1 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1)

/-- **M3b.2 on the example.** With `η = 1`, there is a max-margin direction `u₀` for the data `z`;
the iterates are nonzero after the first step and their direction converges to `u₀`. -/
theorem direction_tendsto :
    ∃ u₀ : EuclideanSpace ℝ (Fin 2), IsMaxMarginDir z u₀ ∧
      (∀ t, 1 ≤ t → gdLogistic z (1 : ℝ) t ≠ 0) ∧
        Tendsto (fun t => (‖gdLogistic z (1 : ℝ) t‖)⁻¹ • gdLogistic z (1 : ℝ) t) atTop (𝓝 u₀) := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  have h := m3b_2 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) u₀ hu₀
  exact ⟨u₀, hu₀, h.1, h.2⟩

end ImplicitBias.NonVacuityM3b
