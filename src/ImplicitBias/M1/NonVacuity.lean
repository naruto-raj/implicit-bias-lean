/-
# M1: the hypotheses can all hold at once (non-vacuity witness)

A theorem whose hypotheses contradict each other is true but says nothing. This file
exhibits one concrete instance in which every hypothesis of M1.4 holds, in the smallest
underdetermined case: one equation, two unknowns.

* `X : ℝ² → ℝ` is the projection onto the first coordinate, so `ker X` is the second axis;
* `y = 1`, `θs = (1, 0)`, `L = 1`, `μ = 1`, `η = 1`.
-/
import ImplicitBias.Spec.M1

namespace ImplicitBias.NonVacuity

/-- The projection of `ℝ²` onto its first coordinate. -/
noncomputable def X : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem X_apply (v : EuclideanSpace ℝ (Fin 2)) : X v = v 0 := rfl

/-- The vector `(1, 0)`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The vector `(0, 1)`; it spans the kernel of `X`. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem X_e₀ : X e₀ = 1 := by
  simp [X_apply, e₀]

theorem X_e₁ : X e₁ = 0 := by
  simp [X_apply, e₁]

theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have h1 : e₁ 1 = 1 := by simp [e₁]
  rw [h] at h1
  simp at h1

theorem e₀_ne_zero : e₀ ≠ 0 := by
  intro h
  have h1 := X_e₀
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem norm_X_le : ‖X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound X zero_le_one fun v => by
    rw [one_mul, X_apply]
    exact PiLp.norm_apply_le v 0

theorem e₁_mem_ker : e₁ ∈ LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
  rw [LinearMap.mem_ker]
  exact X_e₁

/-- A vector orthogonal to the kernel has second coordinate zero. -/
theorem apply_one_eq_zero {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ (LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ) : v 1 = 0 := by
  have h := (Submodule.mem_orthogonal _ v).mp hv e₁ e₁_mem_ker
  unfold e₁ at h
  rw [EuclideanSpace.inner_single_left] at h
  simpa using h

theorem coercive (v : EuclideanSpace ℝ (Fin 2))
    (hv : v ∈ (LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ) :
    1 * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2 := by
  have h1 := apply_one_eq_zero hv
  rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h1, X_apply,
    Real.norm_eq_abs, sq_abs]
  norm_num

theorem e₀_mem_orthogonal_ker :
    e₀ ∈ (LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  have hu0 : u 0 = 0 := LinearMap.mem_ker.mp hu
  unfold e₀
  rw [EuclideanSpace.inner_single_right, hu0]
  simp

theorem isLSSolution_e₀ : IsLSSolution X 1 e₀ := by
  unfold IsLSSolution
  rw [X_e₀, sub_self, map_zero]

/-- **Non-vacuity of M1.4.** All of its hypotheses hold for `X`, `y = 1`, `θs = e₀`,
`η = L = μ = 1`; moreover `θs ≠ 0` and `ker X` contains the non-zero vector `e₁`. -/
theorem hypotheses_satisfiable :
    ∃ (η L μ : ℝ) (θs : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ ‖X‖ ^ 2 ≤ L ∧ 0 < μ ∧
      (∀ v ∈ (LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ,
        μ * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2) ∧
      0 < η ∧ η * L ≤ 1 ∧
      θs ∈ (LinearMap.ker (X : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ))ᗮ ∧
      IsLSSolution X 1 θs ∧ θs ≠ 0 ∧ e₁ ≠ 0 ∧ X e₁ = 0 :=
  ⟨1, 1, 1, e₀, one_pos, pow_le_one₀ (norm_nonneg _) norm_X_le, one_pos, coercive,
    one_pos, by norm_num, e₀_mem_orthogonal_ker, isLSSolution_e₀, e₀_ne_zero, e₁_ne_zero, X_e₁⟩

end ImplicitBias.NonVacuity
