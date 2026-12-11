/-
# M3p: the hypotheses hold on data that M3n.3 does not cover (non-vacuity witness)

With `z 0 = (-1, 0)`, `z 1 = (0, -1)` the samples of `ImplicitBias/M3a/NonVacuity.lean`, put

    yd 0 = (1/2) • z 0 = (-1/2, 0),      yd 1 = (1/2) • z 0 - (1/2) • z 1 = (-1/2, 1/2).

* `ud = -z 0 = (1, 0)` is the max-margin direction, with margin `1/2` (certificate
  `ad = (2, 0)`, as in `ImplicitBias/M3m/NonVacuity.lean`);
* both samples are support vectors;
* every representation `ud = -∑ α i • yd i` has `α 1 = 0`. So no dual certificate is positive
  on every support vector: the hypothesis of M3m.3 and M3n.3 fails on this data;
* the hypotheses of M3p.3 hold with `w₀ = 0` and `η = 1`.

So M3p applies to data on which M3n.3 says nothing.
-/
import ImplicitBias.Spec.M3p
import ImplicitBias.M3m.NonVacuity

set_option maxHeartbeats 100000

namespace ImplicitBias.NonVacuityM3p

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3j ImplicitBias.NonVacuityM3m

/-- The samples `yd 0 = (-1/2, 0)`, `yd 1 = (-1/2, 1/2)`. -/
noncomputable def yd : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i => if i = 0 then (1 / 2 : ℝ) • z 0 else (1 / 2 : ℝ) • z 0 - (1 / 2 : ℝ) • z 1

theorem yd_zero : yd 0 = (1 / 2 : ℝ) • z 0 := ite_eq_left rfl

theorem yd_one : yd 1 = (1 / 2 : ℝ) • z 0 - (1 / 2 : ℝ) • z 1 := ite_eq_right (by decide)

theorem inner_ud_yd_zero : inner ℝ ud (yd 0) = -(1 / 2) := by
  show inner ℝ (-z 0) (yd 0) = -(1 / 2)
  simp only [yd_zero, inner_neg_left, real_inner_smul_right, g00]
  norm_num

theorem inner_ud_yd_one : inner ℝ ud (yd 1) = -(1 / 2) := by
  show inner ℝ (-z 0) (yd 1) = -(1 / 2)
  simp only [yd_one, inner_neg_left, inner_sub_right, real_inner_smul_right, g00, g01]
  norm_num

theorem norm_yd_le (i : Fin 2) : ‖yd i‖ ≤ 1 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [yd_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      norm_z_eq_one]
    norm_num
  · have hsq : ‖yd 1‖ ^ 2 = 1 / 2 := by
      rw [norm_sq_eq_inner_sq]
      simp only [yd_one, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, g00, g01, g10, g11]
      norm_num
    nlinarith [norm_nonneg (yd 1), hsq]

theorem separable_yd : Separable yd :=
  ⟨ud, Fin.forall_fin_two.mpr
    ⟨by rw [inner_ud_yd_zero]; norm_num, by rw [inner_ud_yd_one]; norm_num⟩⟩

theorem margin_ud_yd : margin yd ud = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have h := margin_le yd ud 0
    rw [inner_ud_yd_zero] at h
    linarith
  · rw [le_margin_iff]
    exact Fin.forall_fin_two.mpr
      ⟨by rw [inner_ud_yd_zero]; norm_num, by rw [inner_ud_yd_one]; norm_num⟩

theorem ud_rep_yd : ud = -∑ i, ad i • yd i := by
  show -z 0 = -∑ i, ad i • yd i
  rw [Fin.sum_univ_two, ad_zero, ad_one, yd_zero, zero_smul, add_zero, smul_smul]
  norm_num

theorem ad_slack_yd (i : Fin 2) : ad i * (-inner ℝ ud (yd i) - margin yd ud) = 0 := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [inner_ud_yd_zero, margin_ud_yd]
    norm_num
  · rw [ad_one, zero_mul]

/-- `ud` is the max-margin direction of `yd`, by the certificate (M3j.0). -/
theorem ud_isMaxMarginDir_yd : IsMaxMarginDir yd ud :=
  m3j_0 yd ud ad norm_ud ad_nonneg ud_rep_yd ad_slack_yd

/-- Both samples are support vectors. -/
theorem support_yd (i : Fin 2) : IsSupportVector yd ud i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · unfold IsSupportVector
    rw [inner_ud_yd_zero, margin_ud_yd]
    norm_num
  · unfold IsSupportVector
    rw [inner_ud_yd_one, margin_ud_yd]
    norm_num

/-- Every representation of `ud` by the samples has weight zero on `yd 1`. -/
theorem weight_one_eq_zero (α : Fin 2 → ℝ) (hrep : ud = -∑ i, α i • yd i) : α 1 = 0 := by
  have hud1 : inner ℝ ud (z 1) = 0 := by
    show inner ℝ (-z 0) (z 1) = 0
    rw [inner_neg_left, g01, neg_zero]
  have h : inner ℝ ud (z 1) = inner ℝ (-∑ i, α i • yd i) (z 1) := by
    rw [← hrep]
  rw [hud1] at h
  simp only [Fin.sum_univ_two, yd_zero, yd_one, inner_neg_left, inner_add_left,
    inner_sub_left, real_inner_smul_left, g01, g11] at h
  linarith

/-- **The hypothesis of M3m.3 and M3n.3 fails on this data**: no weights that represent
`ud` are positive on every support vector. -/
theorem no_positive_certificate :
    ¬ ∃ α : Fin 2 → ℝ, ud = -∑ i, α i • yd i ∧ ∀ i, IsSupportVector yd ud i → 0 < α i := by
  rintro ⟨α, hrep, hpos⟩
  have h1 := hpos 1 (support_yd 1)
  rw [weight_one_eq_zero α hrep] at h1
  exact lt_irrefl (0 : ℝ) h1

theorem expLoss_zero_yd : expLoss yd 0 = 1 := by
  unfold expLoss
  simp only [inner_zero_left, Real.exp_zero, Fin.sum_univ_two]
  norm_num

/-- **The hypotheses of M3p.3 hold** for `yd`, `ud`, `w₀ = 0` and `η = 1`. -/
theorem m3p_hypotheses_satisfiable :
    (∀ i, ‖yd i‖ ≤ 1) ∧ Separable yd ∧ (0 : ℝ) < 1
      ∧ (1 : ℝ) * expLoss yd 0 ≤ 1 ∧ IsMaxMarginDir yd ud :=
  ⟨norm_yd_le, separable_yd, one_pos, le_of_eq (by rw [expLoss_zero_yd, mul_one]),
    ud_isMaxMarginDir_yd⟩

end ImplicitBias.NonVacuityM3p
