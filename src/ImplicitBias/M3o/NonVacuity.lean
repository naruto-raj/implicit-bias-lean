/-
# M3o: the hypotheses hold on a set of positive measure (non-vacuity witness)

The statements of M3o are of the form "for almost every dataset `z`: if `‖z i‖ ≤ 1` and `z`
is separable, then …". They would be empty if the set of such datasets had measure zero.
It does not: when `V ≠ 0`, the datasets with `‖z i‖ ≤ 1` that are separable contain a
nonempty open set, so they have positive Lebesgue measure (`volume_separable_pos`).

The open set: all datasets whose samples are within `1/4` of `-(1/2) • u`, for a unit
vector `u`. Such a sample has norm at most `3/4` and `⟪u, z i⟫ ≤ -1/2 + 1/4 < 0`.
-/
import ImplicitBias.Spec.M3o
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- A dataset whose samples are all within `1/4` of `-(1/2) • u`, `u` a unit vector, has
norms at most one and is separated by `u`. -/
theorem separable_of_near {u : V} (hu : ‖u‖ = 1) (z : Fin n → V)
    (hz : ∀ i, ‖z i - (-(1 / 2 : ℝ)) • u‖ < 1 / 4) : (∀ i, ‖z i‖ ≤ 1) ∧ Separable z := by
  have hp : ‖(-(1 / 2 : ℝ)) • u‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hu,
      mul_one]
  constructor
  · intro i
    have h1 := norm_add_le (z i - (-(1 / 2 : ℝ)) • u) ((-(1 / 2 : ℝ)) • u)
    rw [sub_add_cancel] at h1
    linarith [hz i]
  · unfold Separable
    refine ⟨u, fun i => ?_⟩
    have e : inner ℝ u (z i)
        = inner ℝ u (z i - (-(1 / 2 : ℝ)) • u) + inner ℝ u ((-(1 / 2 : ℝ)) • u) := by
      rw [← inner_add_right, sub_add_cancel]
    have h1 := real_inner_le_norm u (z i - (-(1 / 2 : ℝ)) • u)
    rw [hu, one_mul] at h1
    have h2 : inner ℝ u ((-(1 / 2 : ℝ)) • u) = -(1 / 2) := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      norm_num
    rw [e, h2]
    linarith [hz i]

/-- **The separable datasets with `‖z i‖ ≤ 1` have positive Lebesgue measure** when
`V ≠ 0`. So the hypotheses inside `∀ᵐ` in M3o.1 and M3o.2 are satisfied on a set that is not
null. -/
theorem volume_separable_pos [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] :
    0 < (volume : Measure (Fin n → V)) {z : Fin n → V | (∀ i, ‖z i‖ ≤ 1) ∧ Separable z} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨u, hu⟩ : ∃ u : V, ‖u‖ = 1 :=
    ⟨(‖v‖)⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']⟩
  have hsub : Metric.ball (fun _ : Fin n => (-(1 / 2 : ℝ)) • u) (1 / 4)
      ⊆ {z : Fin n → V | (∀ i, ‖z i‖ ≤ 1) ∧ Separable z} := by
    intro z hz
    have hz' := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 4)).mp (Metric.mem_ball.mp hz)
    refine separable_of_near hu z (fun i => ?_)
    have h := hz' i
    rw [dist_eq_norm] at h
    exact h
  have hpos : 0 < (volume : Measure (Fin n → V))
      (Metric.ball (fun _ : Fin n => (-(1 / 2 : ℝ)) • u) (1 / 4)) :=
    Metric.isOpen_ball.measure_pos _ ⟨_, Metric.mem_ball_self (by norm_num)⟩
  exact lt_of_lt_of_le hpos (measure_mono hsub)

end ImplicitBias
