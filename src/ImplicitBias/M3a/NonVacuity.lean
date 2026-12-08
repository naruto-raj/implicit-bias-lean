/-
# M3a: the hypotheses can all hold at once (non-vacuity witness)

Concrete data satisfying every hypothesis of M3a.2 and M3a.3: two samples in `ℝ²`,

    z 0 = (-1, 0),    z 1 = (0, -1),

i.e. the points `(1, 0)` and `(0, 1)`, both with label `+1`. They have norm `1`, they are
separated by `u = (1, 1)`, and `n = 2 ≠ 0`. The step size `η = 1` satisfies `0 < η ≤ 1`.
A max-margin direction then exists by M3a.1.
-/
import ImplicitBias.M3a.Existence

namespace ImplicitBias.NonVacuityM3a

/-- The signed samples `z 0 = (-1, 0)`, `z 1 = (0, -1)`. -/
noncomputable def z : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i => -EuclideanSpace.single i 1

theorem norm_z_le (i : Fin 2) : ‖z i‖ ≤ 1 := by
  show ‖-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
  rw [norm_neg, PiLp.norm_single]
  simp

theorem separable_z : Separable z := by
  refine ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, fun i => ?_⟩
  show inner ℝ (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
    (-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) < 0
  rw [inner_neg_right, EuclideanSpace.inner_single_right]
  fin_cases i <;> simp

/-- **Non-vacuity of M3a.2 and M3a.3.** The data `z` has `‖z i‖ ≤ 1` and is separable,
`η = 1` satisfies `0 < η ≤ 1`, and a max-margin direction `u₀` exists. -/
theorem hypotheses_satisfiable :
    ∃ (η : ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖z i‖ ≤ 1) ∧ Separable z ∧ 0 < η ∧ η ≤ 1 ∧ IsMaxMarginDir z u₀ := by
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_isMaxMarginDir_proved z separable_z
  exact ⟨1, u₀, norm_z_le, separable_z, one_pos, le_refl 1, hu₀⟩

end ImplicitBias.NonVacuityM3a
