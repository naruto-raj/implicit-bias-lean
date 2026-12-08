/-
# M1.5: convergence for every step size with `η L < 2`

For step sizes beyond `η L ≤ 1` the sharp estimate of M1.4 is not available, but a cruder
one is enough for convergence:

    ‖v - η • X† (X v)‖² ≤ ‖v‖² - η (2 - η L) ‖X v‖².

On `(ker X)ᗮ` the map `X` is bounded below (`μ ‖v‖² ≤ ‖X v‖²` for some `μ > 0`, because the
space is finite-dimensional), so the squared error contracts by `1 - η (2 - η L) μ < 1`
at every step.
-/
import ImplicitBias.M1.Rate

open Filter Topology

namespace ImplicitBias

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- `X` is bounded below on `(ker X)ᗮ`: finite dimension supplies some `μ > 0`. -/
theorem exists_coercive (X : E →L[ℝ] F) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ, μ * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2 := by
  -- `X` restricted to `(ker X)ᗮ` is injective
  have hker : LinearMap.ker
      ((X : E →ₗ[ℝ] F).domRestrict (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    have hXm : X (m : E) = 0 := hm
    have hmk : (m : E) ∈ LinearMap.ker (X : E →ₗ[ℝ] F) := LinearMap.mem_ker.mpr hXm
    have h0 : inner ℝ (m : E) (m : E) = 0 := (Submodule.mem_orthogonal _ _).mp m.2 _ hmk
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  -- an injective linear map on a finite-dimensional space is bounded below
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hKpos : 0 < (K : ℝ) := NNReal.coe_pos.mpr hK0
  refine ⟨((K : ℝ) ^ 2)⁻¹, inv_pos.mpr (pow_pos hKpos 2), ?_⟩
  intro v hv
  have h1 := hK.le_mul_dist (⟨v, hv⟩ : (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  have h2 : ‖v‖ ≤ (K : ℝ) * ‖X v‖ := h1
  have h3 : ‖v‖ ^ 2 ≤ ((K : ℝ) * ‖X v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow] at h3
  rw [inv_mul_le_iff₀ (pow_pos hKpos 2)]
  exact h3

/-- The crude one-step estimate, valid for every step size. -/
theorem norm_sub_smul_adjoint_sq_le (X : E →L[ℝ] F) {η L : ℝ} (hXL : ‖X‖ ^ 2 ≤ L) (v : E) :
    ‖v - η • (ContinuousLinearMap.adjoint X) (X v)‖ ^ 2
      ≤ ‖v‖ ^ 2 - η * (2 - η * L) * ‖X v‖ ^ 2 := by
  have hadj : ‖ContinuousLinearMap.adjoint X‖ ^ 2 ≤ L := by
    rw [LinearIsometryEquiv.norm_map]
    exact hXL
  have h1 := norm_apply_sq_le (ContinuousLinearMap.adjoint X) hadj (X v)
  have hcross : inner ℝ v (η • (ContinuousLinearMap.adjoint X) (X v)) = η * ‖X v‖ ^ 2 := by
    rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hnorm : ‖η • (ContinuousLinearMap.adjoint X) (X v)‖ ^ 2
      = η ^ 2 * ‖(ContinuousLinearMap.adjoint X) (X v)‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [norm_sub_sq_real, hcross, hnorm]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg η)]

/-- The error of gradient descent obeys `e_{j+1} = e_j - η • X† (X e_j)`. -/
theorem gdLS_succ_sub (X : E →L[ℝ] F) (y : F) (η : ℝ) {θs : E} (hs : IsLSSolution X y θs)
    (j : ℕ) :
    gdLS X y η 0 (j + 1) - θs
      = (gdLS X y η 0 j - θs)
        - η • (ContinuousLinearMap.adjoint X) (X (gdLS X y η 0 j - θs)) := by
  have hs' : (ContinuousLinearMap.adjoint X) (X θs - y) = 0 := hs
  have hsplit : X (gdLS X y η 0 j) - y = X (gdLS X y η 0 j - θs) + (X θs - y) := by
    rw [map_sub]
    abel
  rw [gdLS, hsplit, map_add, hs', add_zero]
  abel

/-- Gradient descent from `0` converges to the least-squares solution orthogonal to
`ker X`, for every step size with `η L < 2`. -/
theorem tendsto_gdLS (X : E →L[ℝ] F) (y : F) {η L : ℝ}
    (_hL : 0 < L) (hXL : ‖X‖ ^ 2 ≤ L) (hη : 0 < η) (hηL : η * L < 2)
    {θs : E} (hθs : θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) (hs : IsLSSolution X y θs) :
    Tendsto (gdLS X y η 0) atTop (𝓝 θs) := by
  obtain ⟨μ, hμ, hcoer⟩ := exists_coercive X
  have hmem : ∀ j : ℕ, gdLS X y η 0 j - θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ :=
    fun j => Submodule.sub_mem _ (gdLS_mem_orthogonal_ker X y η j) hθs
  have h2ηL : 0 < η * (2 - η * L) := mul_pos hη (by linarith)
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = η * (2 - η * L) * μ := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc_def]
    exact mul_pos h2ηL hμ
  -- the squared error contracts by `1 - c` per step
  have hone : ∀ j : ℕ, ‖gdLS X y η 0 (j + 1) - θs‖ ^ 2
      ≤ (1 - c) * ‖gdLS X y η 0 j - θs‖ ^ 2 := by
    intro j
    rw [gdLS_succ_sub X y η hs j, hc_def]
    have h1 := norm_sub_smul_adjoint_sq_le X hXL (η := η) (gdLS X y η 0 j - θs)
    have h2 := hcoer _ (hmem j)
    nlinarith [mul_le_mul_of_nonneg_left h2 h2ηL.le]
  have hρ0 : 0 ≤ max (1 - c) 0 := le_max_right _ _
  have hρ1 : max (1 - c) 0 < 1 := max_lt (by linarith) one_pos
  have hbound : ∀ j : ℕ, ‖gdLS X y η 0 j - θs‖ ^ 2
      ≤ (max (1 - c) 0) ^ j * ‖θs‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      have h0 : gdLS X y η 0 0 = 0 := by simp [gdLS]
      simp [h0]
    | succ i ih =>
      calc ‖gdLS X y η 0 (i + 1) - θs‖ ^ 2
          ≤ (1 - c) * ‖gdLS X y η 0 i - θs‖ ^ 2 := hone i
        _ ≤ max (1 - c) 0 * ‖gdLS X y η 0 i - θs‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ max (1 - c) 0 * ((max (1 - c) 0) ^ i * ‖θs‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = (max (1 - c) 0) ^ (i + 1) * ‖θs‖ ^ 2 := by ring
  have hlim : Tendsto (fun j : ℕ => (max (1 - c) 0) ^ j * ‖θs‖ ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (‖θs‖ ^ 2)
    rwa [zero_mul] at h
  have hsq : Tendsto (fun j : ℕ => ‖gdLS X y η 0 j - θs‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun j => sq_nonneg _) hbound hlim
  -- from `‖e_j‖² → 0` to `θ_j → θs`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsq) (ε ^ 2) (pow_pos hε 2)
  refine ⟨N, fun j hj => ?_⟩
  have h := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h

/-- **M1.5 is proved.** -/
theorem m1_5 (X : E →L[ℝ] F) (y : F) : M1_5 X y :=
  fun _ _ hL hXL hη hηL _ hθs hs => tendsto_gdLS X y hL hXL hη hηL hθs hs

end ImplicitBias
