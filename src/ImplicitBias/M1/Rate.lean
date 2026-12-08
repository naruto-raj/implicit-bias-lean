/-
# M1.4: the exact linear rate

Write `e_k = θ_k - θs` for the error of gradient descent. Then `e_{k+1} = T e_k` with
`T v = v - η • X† (X v)`, and every `e_k` lies in `(ker X)ᗮ`. The key estimate is

    ‖T v‖ ≤ (1 - η μ) ‖v‖        for `v` and `T v` in `(ker X)ᗮ`.

Proof of the estimate, without the spectral theorem: `B(u, w) = ⟪T u, w⟫ = ⟪u, w⟫ - η ⟪X u, X w⟫`
is a symmetric form with `0 ≤ B(u, u)` (because `η ‖X‖² ≤ 1`) and `B(u, u) ≤ (1 - η μ) ‖u‖²`
on `(ker X)ᗮ`. Cauchy–Schwarz for `B` gives
`‖T v‖⁴ = B(v, T v)² ≤ B(v, v) B(T v, T v) ≤ (1 - η μ)² ‖v‖² ‖T v‖²`.
-/
import ImplicitBias.M1.LS

namespace ImplicitBias

/-- Cauchy–Schwarz in its bare form: if `s² a + 2 s t b + t² c ≥ 0` for all `s, t`,
then `b² ≤ a c`. -/
theorem sq_le_mul_of_quadratic_nonneg {a b c : ℝ}
    (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by linarith [h 1 0]
  have hc : 0 ≤ c := by linarith [h 0 1]
  by_contra hle
  have hlt : a * c < b ^ 2 := not_le.mp hle
  have h1 := h c (-b)
  have h2 := h (-b) a
  have h3 := h 1 (-b)
  have hc0 : c = 0 := by
    by_contra hne
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
    nlinarith [mul_pos hcpos (sub_pos.mpr hlt)]
  have ha0 : a = 0 := by
    by_contra hne
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
    nlinarith [mul_pos hapos (sub_pos.mpr hlt)]
  rw [ha0, hc0] at h3 hlt
  nlinarith

/-- Expansion of `‖s • a + t • b‖²` in a real inner product space. -/
theorem norm_smul_add_smul_sq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a b : G) (s t : ℝ) :
    ‖s • a + t • b‖ ^ 2 = s ^ 2 * ‖a‖ ^ 2 + 2 * s * t * inner ℝ a b + t ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- `‖X u‖² ≤ L ‖u‖²` when `‖X‖² ≤ L`. -/
theorem norm_apply_sq_le (X : E →L[ℝ] F) {L : ℝ} (hXL : ‖X‖ ^ 2 ≤ L) (u : E) :
    ‖X u‖ ^ 2 ≤ L * ‖u‖ ^ 2 := by
  calc ‖X u‖ ^ 2 ≤ (‖X‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm u) 2
    _ = ‖X‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
    _ ≤ L * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hXL (sq_nonneg _)

/-- **Key estimate.** One error step contracts by `1 - η μ` on `(ker X)ᗮ`. -/
theorem norm_sub_smul_adjoint_le (X : E →L[ℝ] F) {η L μ : ℝ}
    (hXL : ‖X‖ ^ 2 ≤ L) (hη : 0 < η) (hηL : η * L ≤ 1)
    (hcoer : ∀ v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ, μ * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2)
    {v : E} (hv : v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ)
    (hTv : v - η • (ContinuousLinearMap.adjoint X) (X v) ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) :
    ‖v - η • (ContinuousLinearMap.adjoint X) (X v)‖ ≤ (1 - η * μ) * ‖v‖ := by
  -- the form `B(u, u) = ‖u‖² - η ‖X u‖²` is nonnegative
  have hpsd : ∀ u : E, 0 ≤ ‖u‖ ^ 2 - η * ‖X u‖ ^ 2 := by
    intro u
    have h1 := norm_apply_sq_le X hXL u
    have h2 : η * ‖X u‖ ^ 2 ≤ η * (L * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
    have h3 : η * L * ‖u‖ ^ 2 ≤ 1 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hηL (sq_nonneg _)
    linarith
  -- name `w = T v`
  have e1 : inner ℝ (v - η • (ContinuousLinearMap.adjoint X) (X v))
      (v - η • (ContinuousLinearMap.adjoint X) (X v))
      = inner ℝ v (v - η • (ContinuousLinearMap.adjoint X) (X v))
        - η * inner ℝ (X v) (X (v - η • (ContinuousLinearMap.adjoint X) (X v))) := by
    rw [inner_sub_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨w, hw⟩ : ∃ w : E, w = v - η • (ContinuousLinearMap.adjoint X) (X v) := ⟨_, rfl⟩
  rw [← hw] at e1 hTv ⊢
  -- `‖w‖² = B(v, w)`
  have hBw : ‖w‖ ^ 2 = inner ℝ v w - η * inner ℝ (X v) (X w) := by
    rw [← real_inner_self_eq_norm_sq]
    exact e1
  -- Cauchy–Schwarz for `B`
  have hquad : ∀ s t : ℝ, 0 ≤ s ^ 2 * (‖v‖ ^ 2 - η * ‖X v‖ ^ 2)
      + 2 * s * t * (inner ℝ v w - η * inner ℝ (X v) (X w))
      + t ^ 2 * (‖w‖ ^ 2 - η * ‖X w‖ ^ 2) := by
    intro s t
    have h := hpsd (s • v + t • w)
    rw [norm_smul_add_smul_sq, map_add, map_smul, map_smul, norm_smul_add_smul_sq] at h
    linarith
  have hcs := sq_le_mul_of_quadratic_nonneg hquad
  rw [← hBw] at hcs
  -- upper bounds on `(ker X)ᗮ`
  have hqv := hpsd v
  have hqw := hpsd w
  have huv : ‖v‖ ^ 2 - η * ‖X v‖ ^ 2 ≤ (1 - η * μ) * ‖v‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hcoer v hv) hη.le]
  have huw : ‖w‖ ^ 2 - η * ‖X w‖ ^ 2 ≤ (1 - η * μ) * ‖w‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hcoer w hTv) hη.le]
  have hprod : (‖w‖ ^ 2) ^ 2 ≤ ((1 - η * μ) * ‖v‖ ^ 2) * ((1 - η * μ) * ‖w‖ ^ 2) :=
    le_trans hcs (mul_le_mul huv huw hqw (le_trans hqv huv))
  by_cases hw0 : w = 0
  · -- `w = 0`: only need `0 ≤ (1 - η μ) ‖v‖`
    rw [hw0, norm_zero]
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hc : 0 ≤ 1 - η * μ :=
        le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans hqv huv) (pow_pos hvpos 2)
      exact mul_nonneg hc hvpos.le
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw2 : 0 < ‖w‖ ^ 2 := pow_pos hwpos 2
    have hc : 0 ≤ 1 - η * μ :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact le_trans hqw huw) hw2
    have h2 : ‖w‖ ^ 2 ≤ ((1 - η * μ) * ‖v‖) ^ 2 := by
      have h3 : ‖w‖ ^ 2 * ‖w‖ ^ 2 ≤ ((1 - η * μ) * ‖v‖) ^ 2 * ‖w‖ ^ 2 := by
        nlinarith [hprod]
      exact le_of_mul_le_mul_right h3 hw2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp h2

/-- The error contracts by `(1 - η μ)` per step. -/
theorem norm_gdLS_sub_le (X : E →L[ℝ] F) (y : F) {η L μ : ℝ}
    (_hL : 0 < L) (hXL : ‖X‖ ^ 2 ≤ L) (_hμ : 0 < μ)
    (hcoer : ∀ v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ, μ * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2)
    (hη : 0 < η) (hηL : η * L ≤ 1)
    {θs : E} (hθs : θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ) (hs : IsLSSolution X y θs) (k : ℕ) :
    ‖gdLS X y η 0 k - θs‖ ≤ (1 - η * μ) ^ k * ‖θs‖ := by
  have hs' : (ContinuousLinearMap.adjoint X) (X θs - y) = 0 := hs
  have hmem : ∀ j : ℕ, gdLS X y η 0 j - θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ :=
    fun j => Submodule.sub_mem _ (gdLS_mem_orthogonal_ker X y η j) hθs
  -- the error satisfies `e_{j+1} = e_j - η • X† (X e_j)`
  have hstep : ∀ j : ℕ, gdLS X y η 0 (j + 1) - θs
      = (gdLS X y η 0 j - θs)
        - η • (ContinuousLinearMap.adjoint X) (X (gdLS X y η 0 j - θs)) := by
    intro j
    have hsplit : X (gdLS X y η 0 j) - y = X (gdLS X y η 0 j - θs) + (X θs - y) := by
      rw [map_sub]
      abel
    rw [gdLS, hsplit, map_add, hs', add_zero]
    abel
  by_cases hc : 0 ≤ 1 - η * μ
  · induction k with
    | zero =>
      have h0 : gdLS X y η 0 0 = 0 := by simp [gdLS]
      simp [h0]
    | succ j ih =>
      have hTmem : (gdLS X y η 0 j - θs)
          - η • (ContinuousLinearMap.adjoint X) (X (gdLS X y η 0 j - θs))
          ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ := by
        rw [← hstep j]
        exact hmem (j + 1)
      have hcontr := norm_sub_smul_adjoint_le X hXL hη hηL hcoer (hmem j) hTmem
      rw [hstep j]
      calc ‖(gdLS X y η 0 j - θs)
              - η • (ContinuousLinearMap.adjoint X) (X (gdLS X y η 0 j - θs))‖
          ≤ (1 - η * μ) * ‖gdLS X y η 0 j - θs‖ := hcontr
        _ ≤ (1 - η * μ) * ((1 - η * μ) ^ j * ‖θs‖) := mul_le_mul_of_nonneg_left ih hc
        _ = (1 - η * μ) ^ (j + 1) * ‖θs‖ := by ring
  · -- `1 - η μ < 0` forces `(ker X)ᗮ = 0`, so both sides vanish
    have hS0 : ∀ v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ, v = 0 := by
      intro v hv
      by_contra hv0
      have hvpos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv0) 2
      have hμL : μ ≤ L :=
        le_of_mul_le_mul_right (le_trans (hcoer v hv) (norm_apply_sq_le X hXL v)) hvpos
      apply hc
      nlinarith [mul_le_mul_of_nonneg_left hμL hη.le]
    rw [hS0 _ (hmem k), hS0 θs hθs]
    simp

/-- **M1.4 is proved.** -/
theorem m1_4 (X : E →L[ℝ] F) (y : F) : M1_4 X y :=
  fun _ _ _ hL hXL hμ hcoer hη hηL _ hθs hs k =>
    norm_gdLS_sub_le X y hL hXL hμ hcoer hη hηL hθs hs k

end ImplicitBias
