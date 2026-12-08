/-
# M1 proofs: gradient descent on least squares

Proofs of the statements in `ImplicitBias/Spec/M1.lean`. Proved so far: M1.0, M1.1, M1.2 and M1.3.
-/
import ImplicitBias.Spec.M1

open Filter Topology

namespace ImplicitBias

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Normal-equation solutions are exactly the minimisers of `‖X θ - y‖`. -/
theorem isLSSolution_iff_forall_norm_le (X : E →L[ℝ] F) (y : F) (θ : E) :
    IsLSSolution X y θ ↔ ∀ θ' : E, ‖X θ - y‖ ≤ ‖X θ' - y‖ := by
  unfold IsLSSolution
  constructor
  · -- normal equations ⇒ minimiser: the residual is orthogonal to `range X`
    intro h θ'
    have hdecomp : X θ' - y = (X θ - y) + X (θ' - θ) := by
      rw [map_sub]
      abel
    have hcross : inner ℝ (X θ - y) (X (θ' - θ)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, h, inner_zero_left]
    have hsq : ‖X θ' - y‖ ^ 2 = ‖X θ - y‖ ^ 2 + ‖X (θ' - θ)‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, hcross]
      ring
    have h1 : ‖X θ - y‖ ^ 2 ≤ ‖X θ' - y‖ ^ 2 := by
      rw [hsq]
      linarith [sq_nonneg ‖X (θ' - θ)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  · -- minimiser ⇒ normal equations: step along the gradient `g` and compare
    intro h
    obtain ⟨g, hg⟩ : ∃ g : E, g = (ContinuousLinearMap.adjoint X) (X θ - y) := ⟨_, rfl⟩
    rw [← hg]
    by_contra hne
    have hb : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have ha : ‖X g‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖g‖ ^ 2 := by
      calc ‖X g‖ ^ 2 ≤ (‖X‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm g) 2
        _ = ‖X‖ ^ 2 * ‖g‖ ^ 2 := mul_pow _ _ _
    -- comparing `θ` with `θ - t • g` gives `2 t ‖g‖² ≤ t² ‖X g‖²` for every `t`
    have key : ∀ t : ℝ, 2 * t * ‖g‖ ^ 2 ≤ t ^ 2 * ‖X g‖ ^ 2 := by
      intro t
      have hdecomp : X (θ - t • g) - y = (X θ - y) - t • X g := by
        rw [map_sub, map_smul]
        abel
      have hcross : inner ℝ (X θ - y) (t • X g) = t * ‖g‖ ^ 2 := by
        rw [real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, ← hg,
          real_inner_self_eq_norm_sq]
      have hnorm : ‖t • X g‖ ^ 2 = t ^ 2 * ‖X g‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hsq : ‖X (θ - t • g) - y‖ ^ 2
          = ‖X θ - y‖ ^ 2 - 2 * (t * ‖g‖ ^ 2) + t ^ 2 * ‖X g‖ ^ 2 := by
        rw [hdecomp, norm_sub_sq_real, hcross, hnorm]
      have h1 : ‖X θ - y‖ ^ 2 ≤ ‖X (θ - t • g) - y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (h (θ - t • g)) 2
      rw [hsq] at h1
      linarith
    -- take `t = 1 / (‖X‖² + 1)`: then `t ‖X‖² = 1 - t`, which contradicts `key t`
    have hden : 0 < ‖X‖ ^ 2 + 1 := by linarith [sq_nonneg ‖X‖]
    obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = (‖X‖ ^ 2 + 1)⁻¹ := ⟨_, rfl⟩
    have ht : 0 < t := by
      rw [ht_def]
      exact inv_pos.mpr hden
    have ht1 : t * (‖X‖ ^ 2 + 1) = 1 := by
      rw [ht_def]
      exact inv_mul_cancel₀ hden.ne'
    have h2 : 2 * t * ‖g‖ ^ 2 ≤ t ^ 2 * (‖X‖ ^ 2 * ‖g‖ ^ 2) :=
      le_trans (key t) (mul_le_mul_of_nonneg_left ha (sq_nonneg t))
    have h4 : t ^ 2 * (‖X‖ ^ 2 * ‖g‖ ^ 2) = t * ‖g‖ ^ 2 - t ^ 2 * ‖g‖ ^ 2 := by
      linear_combination (t * ‖g‖ ^ 2) * ht1
    have h3 : 0 < t * ‖g‖ ^ 2 * (1 + t) := mul_pos (mul_pos ht hb) (by linarith)
    nlinarith [h2, h3, h4]

/-- From `0`, every gradient-descent iterate lies in `(ker X)ᗮ`. -/
theorem gdLS_mem_orthogonal_ker (X : E →L[ℝ] F) (y : F) (η : ℝ) (k : ℕ) :
    gdLS X y η 0 k ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ := by
  -- every gradient `X† v` is orthogonal to `ker X`
  have hgrad : ∀ v : F,
      (ContinuousLinearMap.adjoint X) v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ := by
    intro v
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hXu : X u = 0 := by simpa using hu
    rw [ContinuousLinearMap.adjoint_inner_right, hXu, inner_zero_left]
  induction k with
  | zero => simp [gdLS]
  | succ k ih =>
    rw [gdLS]
    exact Submodule.sub_mem _ ih (Submodule.smul_mem _ _ (hgrad _))

/-- A least-squares solution always exists: project `y` onto the range of `X`. -/
theorem exists_isLSSolution (X : E →L[ℝ] F) (y : F) : ∃ θ : E, IsLSSolution X y θ := by
  obtain ⟨a, ha, z, hz, hyz⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range (X : E →ₗ[ℝ] F)) y
  obtain ⟨θ, hθ⟩ := LinearMap.mem_range.mp ha
  have hθ' : X θ = a := hθ
  refine ⟨θ, ?_⟩
  unfold IsLSSolution
  have hres : X θ - y = -z := by
    rw [hθ', hyz]
    abel
  rw [hres]
  -- `X† (-z) = 0` because `z` is orthogonal to the range of `X`
  have h0 : inner ℝ ((ContinuousLinearMap.adjoint X) (-z))
      ((ContinuousLinearMap.adjoint X) (-z)) = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left]
    have hz' : inner ℝ z (X ((ContinuousLinearMap.adjoint X) (-z))) = 0 :=
      (Submodule.mem_orthogonal' _ z).mp hz _
        (LinearMap.mem_range_self (X : E →ₗ[ℝ] F) _)
    rw [hz', neg_zero]
  exact inner_self_eq_zero.mp h0

/-- There is exactly one least-squares solution orthogonal to `ker X`. -/
theorem existsUnique_lsSolution_orthogonal_ker (X : E →L[ℝ] F) (y : F) :
    ∃! θ : E, θ ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ ∧ IsLSSolution X y θ := by
  obtain ⟨θ₀, h₀⟩ := exists_isLSSolution X y
  -- split `θ₀ = k + θ` with `k ∈ ker X` and `θ ⊥ ker X`
  obtain ⟨k, hk, θ, hθ, hsum⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.ker (X : E →ₗ[ℝ] F)) θ₀
  have hXk : X k = 0 := LinearMap.mem_ker.mp hk
  have hXθ : X θ = X θ₀ := by
    rw [hsum, map_add, hXk, zero_add]
  have hs : (ContinuousLinearMap.adjoint X) (X θ - y) = 0 := by
    rw [hXθ]
    exact h₀
  refine ⟨θ, ⟨hθ, hs⟩, ?_⟩
  rintro θ' ⟨hθ', hs'⟩
  have hs'' : (ContinuousLinearMap.adjoint X) (X θ' - y) = 0 := hs'
  have hd : θ' - θ ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ := Submodule.sub_mem _ hθ' hθ
  have hA : (ContinuousLinearMap.adjoint X) (X (θ' - θ)) = 0 := by
    have hsplit : X (θ' - θ) = (X θ' - y) - (X θ - y) := by
      rw [map_sub]
      abel
    rw [hsplit, map_sub, hs'', hs, sub_zero]
  have hXd : X (θ' - θ) = 0 := by
    have h0 : inner ℝ (X (θ' - θ)) (X (θ' - θ)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hA, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  have hdk : θ' - θ ∈ LinearMap.ker (X : E →ₗ[ℝ] F) := LinearMap.mem_ker.mpr hXd
  have h0 : inner ℝ (θ' - θ) (θ' - θ) = 0 := (Submodule.mem_orthogonal _ _).mp hd _ hdk
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The least-squares solution orthogonal to `ker X` has strictly the smallest norm
among all least-squares solutions. -/
theorem norm_lt_of_isLSSolution (X : E →L[ℝ] F) (y : F) {θs θ : E}
    (hθs : θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) (hs : IsLSSolution X y θs)
    (h : IsLSSolution X y θ) (hne : θ ≠ θs) : ‖θs‖ < ‖θ‖ := by
  have hs' : (ContinuousLinearMap.adjoint X) (X θs - y) = 0 := hs
  have h' : (ContinuousLinearMap.adjoint X) (X θ - y) = 0 := h
  -- the difference `θ - θs` lies in `ker X`
  have hA : (ContinuousLinearMap.adjoint X) (X (θ - θs)) = 0 := by
    have hsplit : X (θ - θs) = (X θ - y) - (X θs - y) := by
      rw [map_sub]
      abel
    rw [hsplit, map_sub, h', hs', sub_zero]
  have hXd : X (θ - θs) = 0 := by
    have h0 : inner ℝ (X (θ - θs)) (X (θ - θs)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hA, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  have hdk : θ - θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F)) := LinearMap.mem_ker.mpr hXd
  -- so it is orthogonal to `θs`, and Pythagoras applies to `θ = (θ - θs) + θs`
  have horth : inner ℝ (θ - θs) θs = 0 := (Submodule.mem_orthogonal _ _).mp hθs _ hdk
  have hdpos : 0 < ‖θ - θs‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have key := norm_add_sq_real (θ - θs) θs
  rw [horth, sub_add_cancel] at key
  have hlt : ‖θs‖ ^ 2 < ‖θ‖ ^ 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlt

/-- **M1.0 is proved.** -/
theorem m1_0 (X : E →L[ℝ] F) (y : F) (θ : E) : M1_0 X y θ :=
  isLSSolution_iff_forall_norm_le X y θ

/-- **M1.1 is proved.** -/
theorem m1_1 (X : E →L[ℝ] F) (y : F) : M1_1 X y :=
  existsUnique_lsSolution_orthogonal_ker X y

/-- **M1.2 is proved.** -/
theorem m1_2 (X : E →L[ℝ] F) (y : F) : M1_2 X y :=
  fun _ _ hθs hs h hne => norm_lt_of_isLSSolution X y hθs hs h hne

/-- **M1.3 is proved.** -/
theorem m1_3 (X : E →L[ℝ] F) (y : F) : M1_3 X y :=
  fun η k => gdLS_mem_orthogonal_ker X y η k

end ImplicitBias
