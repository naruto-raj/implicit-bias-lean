/-
# M3m: the hypotheses hold on data that M3l.3 does not cover (non-vacuity witness)

With `z 0 = (-1, 0)`, `z 1 = (0, -1)` the samples of `ImplicitBias/M3a/NonVacuity.lean`, put

    y 0 = (1/2) • z 0 = (-1/2, 0),      y 1 = (4/5) • z 0 - (3/5) • z 1 = (-4/5, 3/5).

* `u = -z 0 = (1, 0)` is the max-margin direction, with margin `1/2`;
* only `y 0` is a support vector (`-⟪u, y 1⟫ = 4/5`);
* `α = (2, 0)` is a dual certificate, and it is positive on the support vector. So the
  hypotheses of M3m.3 hold;
* the `κ` hypothesis of M3j and M3l.3 fails, for every certificate: `v = z 1 = (0, -1)` is
  orthogonal to `u`, has norm one, and `∑ α i |⟪v, y i⟫| = 0` because `α 1 = 0` is forced
  and `⟪v, y 0⟫ = 0`.

So M3m.3 applies to data on which M3l.3 says nothing.
-/
import ImplicitBias.Spec.M3m
import ImplicitBias.M3j.NonVacuity

namespace ImplicitBias.NonVacuityM3m

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3j

/-- The samples `z` of M3a are orthonormal. -/
theorem inner_z_z (i j : Fin 2) : inner ℝ (z i) (z j) = if i = j then 1 else 0 := by
  show inner ℝ (-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)))
    (-(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) = _
  rw [inner_neg_neg]
  exact (orthonormal_iff_ite.mp
    (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ))) i j

theorem g00 : inner ℝ (z 0) (z 0) = 1 := (inner_z_z 0 0).trans (ite_eq_left rfl)

theorem g11 : inner ℝ (z 1) (z 1) = 1 := (inner_z_z 1 1).trans (ite_eq_left rfl)

theorem g01 : inner ℝ (z 0) (z 1) = 0 := (inner_z_z 0 1).trans (ite_eq_right (by decide))

theorem g10 : inner ℝ (z 1) (z 0) = 0 := (inner_z_z 1 0).trans (ite_eq_right (by decide))

theorem norm_z_eq_one (i : Fin 2) : ‖z i‖ = 1 := by
  have hsq : ‖z i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (inner_z_z i i).trans (ite_eq_left rfl)
  have h1 := Real.sqrt_sq (norm_nonneg (z i))
  rw [hsq, Real.sqrt_one] at h1
  exact h1.symm

/-- The samples `y 0 = (-1/2, 0)`, `y 1 = (-4/5, 3/5)`. -/
noncomputable def y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i => if i = 0 then (1 / 2 : ℝ) • z 0 else (4 / 5 : ℝ) • z 0 - (3 / 5 : ℝ) • z 1

/-- The direction `u = (1, 0)`. -/
noncomputable def ud : EuclideanSpace ℝ (Fin 2) := -z 0

/-- The weights `α = (2, 0)`. -/
noncomputable def ad : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0

theorem y_zero : y 0 = (1 / 2 : ℝ) • z 0 := ite_eq_left rfl

theorem y_one : y 1 = (4 / 5 : ℝ) • z 0 - (3 / 5 : ℝ) • z 1 := ite_eq_right (by decide)

theorem ad_zero : ad 0 = 2 := ite_eq_left rfl

theorem ad_one : ad 1 = 0 := ite_eq_right (by decide)

theorem inner_ud_y_zero : inner ℝ ud (y 0) = -(1 / 2) := by
  show inner ℝ (-z 0) (y 0) = -(1 / 2)
  simp only [y_zero, inner_neg_left, real_inner_smul_right, g00]
  norm_num

theorem inner_ud_y_one : inner ℝ ud (y 1) = -(4 / 5) := by
  show inner ℝ (-z 0) (y 1) = -(4 / 5)
  simp only [y_one, inner_neg_left, inner_sub_right, real_inner_smul_right, g00, g01]
  norm_num

theorem norm_ud : ‖ud‖ = 1 := by
  show ‖-z 0‖ = 1
  rw [norm_neg]
  exact norm_z_eq_one 0

theorem norm_y_le (i : Fin 2) : ‖y i‖ ≤ 1 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [y_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      norm_z_eq_one]
    norm_num
  · have hsq : ‖y 1‖ ^ 2 = 1 := by
      rw [norm_sq_eq_inner_sq]
      simp only [y_one, inner_sub_left, real_inner_smul_left, g00, g01, g10, g11]
      norm_num
    nlinarith [norm_nonneg (y 1), hsq]

theorem separable_y : Separable y :=
  ⟨ud, Fin.forall_fin_two.mpr
    ⟨by rw [inner_ud_y_zero]; norm_num, by rw [inner_ud_y_one]; norm_num⟩⟩

theorem margin_ud : margin y ud = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := margin_le y ud 0
    rw [inner_ud_y_zero] at h
    linarith
  · rw [le_margin_iff]
    exact Fin.forall_fin_two.mpr
      ⟨by rw [inner_ud_y_zero]; norm_num, by rw [inner_ud_y_one]; norm_num⟩

theorem ad_nonneg (i : Fin 2) : 0 ≤ ad i := by
  revert i
  exact Fin.forall_fin_two.mpr ⟨by rw [ad_zero]; norm_num, le_of_eq ad_one.symm⟩

theorem ud_rep : ud = -∑ i, ad i • y i := by
  show -z 0 = -∑ i, ad i • y i
  rw [Fin.sum_univ_two, ad_zero, ad_one, y_zero, zero_smul, add_zero, smul_smul]
  norm_num

theorem ad_slack (i : Fin 2) : ad i * (-inner ℝ ud (y i) - margin y ud) = 0 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [inner_ud_y_zero, margin_ud]
    norm_num
  · rw [ad_one, zero_mul]

/-- `ud` is the max-margin direction of `y`, by the certificate (M3j.0). -/
theorem ud_isMaxMarginDir : IsMaxMarginDir y ud :=
  m3j_0 y ud ad norm_ud ad_nonneg ud_rep ad_slack

/-- `y 1` is not a support vector. -/
theorem not_support_one : ¬ IsSupportVector y ud 1 := by
  intro h
  unfold IsSupportVector at h
  rw [inner_ud_y_one, margin_ud] at h
  norm_num at h

/-- The certificate is positive on every support vector. -/
theorem ad_pos_on_support (i : Fin 2) (h : IsSupportVector y ud i) : 0 < ad i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨fun _ => ?_, fun h => absurd h not_support_one⟩
  rw [ad_zero]
  norm_num

/-- **The hypotheses of M3m.3 hold** for `y`, `ud`, `ad` and `η = 1`. -/
theorem m3m_hypotheses_satisfiable :
    (∀ i, ‖y i‖ ≤ 1) ∧ Separable y ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ IsMaxMarginDir y ud
      ∧ (∀ i, 0 ≤ ad i) ∧ ud = -∑ i, ad i • y i
      ∧ (∀ i, ad i * (-inner ℝ ud (y i) - margin y ud) = 0)
      ∧ (∀ i, IsSupportVector y ud i → 0 < ad i) :=
  ⟨norm_y_le, separable_y, one_pos, le_refl 1, ud_isMaxMarginDir, ad_nonneg, ud_rep, ad_slack,
    ad_pos_on_support⟩

/-- **The `κ` hypothesis of M3j and M3l.3 fails on this data, for every choice of weights
that satisfies the slackness condition** (in particular for every dual certificate). -/
theorem strong_kappa_fails (α : Fin 2 → ℝ)
    (hsl : ∀ i, α i * (-inner ℝ ud (y i) - margin y ud) = 0) :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v ud = 0 →
        κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (y i)| := by
  rintro ⟨κ, hκ, h⟩
  have hα1 : α 1 = 0 := by
    have h1 := hsl 1
    rw [inner_ud_y_one, margin_ud] at h1
    have h3 : (-(-(4 / 5 : ℝ)) - 1 / 2) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h1).resolve_right h3
  have hv : inner ℝ (z 1) ud = 0 := by
    show inner ℝ (z 1) (-z 0) = 0
    rw [inner_neg_right, g10, neg_zero]
  have h1 := h (z 1) hv
  rw [Fin.sum_univ_two, hα1, zero_mul, add_zero, y_zero, real_inner_smul_right, g10, mul_zero,
    abs_zero, mul_zero, norm_z_eq_one, mul_one] at h1
  linarith

end ImplicitBias.NonVacuityM3m
