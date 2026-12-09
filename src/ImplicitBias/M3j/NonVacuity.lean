/-
# M3j: the certificate hypotheses hold on concrete data (non-vacuity witness)

The data are the two samples of `ImplicitBias/M3a/NonVacuity.lean`,

    z 0 = (-1, 0),    z 1 = (0, -1).

Write `s = 1/√2`. The certificate is

    u = s • (1, 1),    α = (s, s),    κ = 1.

* `‖u‖ = 1`, `u = -(α 0 • z 0 + α 1 • z 1)`, and `-⟪u, z i⟫ = s` for both samples, so the
  margin of `u` is `s` and both samples are support vectors;
* by M3j.0, `u` is the max-margin direction;
* if `v` is orthogonal to `u` then `⟪v, z 0⟫ + ⟪v, z 1⟫ = 0`, and
  `∑ α i |⟪v, z i⟫| = ‖v‖`, so `κ = 1` works.

M3j.1 and M3j.2 are then applied with `η = 1`.
-/
import ImplicitBias.M3g.NonVacuity
import ImplicitBias.M3j.Ray
import Mathlib.Analysis.Real.Sqrt

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- If `-⟪w, z i⟫ = c` for every sample, the margin of `w` is `c`. -/
theorem margin_eq_of_forall_eq [NeZero n] (z : Fin n → V) (w : V) {c : ℝ}
    (h : ∀ i, -inner ℝ w (z i) = c) : margin z w = c := by
  refine le_antisymm ?_ ?_
  · have h0 := margin_le z w ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rw [h] at h0
    exact h0
  · rw [le_margin_iff]
    intro i
    exact le_of_eq (h i).symm

end ImplicitBias

namespace ImplicitBias.NonVacuityM3j

open ImplicitBias.NonVacuityM3a ImplicitBias.NonVacuityM3d ImplicitBias.NonVacuityM3g

/-- `s = 1/√2`. -/
noncomputable def s : ℝ := (Real.sqrt 2)⁻¹

theorem s_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

theorem two_mul_s_sq : 2 * s ^ 2 = 1 := by
  show 2 * ((Real.sqrt 2)⁻¹) ^ 2 = 1
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The candidate direction `u = s • (1, 1)`. -/
noncomputable def uc : EuclideanSpace ℝ (Fin 2) := s • w₀

/-- The weights `α = (s, s)`. -/
noncomputable def al : Fin 2 → ℝ := fun _ => s

theorem w₀_eq : w₀ = -(z 0 + z 1) := by
  show (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))
    = -(-EuclideanSpace.single 0 1 + -EuclideanSpace.single 1 1)
  rw [← neg_add, neg_neg]

theorem inner_w₀_w₀ : inner ℝ w₀ w₀ = 2 := by
  have h : inner ℝ w₀ (-(z 0 + z 1)) = 2 := by
    rw [inner_neg_right, inner_add_right, inner_w₀_z_eq, inner_w₀_z_eq]
    norm_num
  rwa [← w₀_eq] at h

theorem norm_uc : ‖uc‖ = 1 := by
  have hsq : ‖uc‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    show inner ℝ (s • w₀) (s • w₀) = 1
    rw [real_inner_smul_left, real_inner_smul_right, inner_w₀_w₀]
    linear_combination two_mul_s_sq
  have h1 := Real.sqrt_sq (norm_nonneg uc)
  rw [hsq, Real.sqrt_one] at h1
  exact h1.symm

theorem inner_uc_z (i : Fin 2) : inner ℝ uc (z i) = -s := by
  show inner ℝ (s • w₀) (z i) = -s
  rw [real_inner_smul_left, inner_w₀_z_eq]
  ring

/-- Both samples are at margin `s`. -/
theorem margin_uc : margin z uc = s :=
  margin_eq_of_forall_eq z uc fun i => by rw [inner_uc_z, neg_neg]

theorem uc_rep : uc = -∑ i, al i • z i := by
  show s • w₀ = -∑ i : Fin 2, s • z i
  rw [Fin.sum_univ_two, ← smul_add, ← smul_neg, ← w₀_eq]

theorem al_nonneg (i : Fin 2) : 0 ≤ al i := s_pos.le

theorem al_slack (i : Fin 2) : al i * (-inner ℝ uc (z i) - margin z uc) = 0 := by
  rw [inner_uc_z, margin_uc, neg_neg, sub_self, mul_zero]

/-- **M3j.0 on the example**: the certificate shows that `uc` is the max-margin direction. -/
theorem uc_isMaxMarginDir : IsMaxMarginDir z uc :=
  m3j_0 z uc al norm_uc al_nonneg uc_rep al_slack

theorem inner_z_eq_neg_coord (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inner ℝ v (z i) = -v i := by
  show inner ℝ v (-(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) = -v i
  rw [inner_neg_right, EuclideanSpace.inner_single_right]
  simp

theorem norm_sq_eq_inner_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = inner ℝ v (z 0) ^ 2 + inner ℝ v (z 1) ^ 2 := by
  rw [inner_z_eq_neg_coord, inner_z_eq_neg_coord, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  ring

/-- The third certificate condition holds with `κ = 1`. -/
theorem kappa_one (v : EuclideanSpace ℝ (Fin 2)) (hv : inner ℝ v uc = 0) :
    1 * ‖v‖ ≤ ∑ i, al i * |inner ℝ v (z i)| := by
  have hc := inner_cert z uc_rep v
  rw [hv, Fin.sum_univ_two] at hc
  have hc2 : (0 : ℝ) = -(s * inner ℝ v (z 0) + s * inner ℝ v (z 1)) := hc
  have hprod : s * (inner ℝ v (z 0) + inner ℝ v (z 1)) = 0 := by linarith
  have hx : inner ℝ v (z 0) + inner ℝ v (z 1) = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h s_pos.ne'
    · exact h
  have hx1 : inner ℝ v (z 1) = -inner ℝ v (z 0) := by linarith
  rw [one_mul, Fin.sum_univ_two]
  show ‖v‖ ≤ s * |inner ℝ v (z 0)| + s * |inner ℝ v (z 1)|
  rw [hx1, abs_neg]
  have hR : 0 ≤ s * |inner ℝ v (z 0)| + s * |inner ℝ v (z 0)| :=
    add_nonneg (mul_nonneg s_pos.le (abs_nonneg _)) (mul_nonneg s_pos.le (abs_nonneg _))
  have hsq : ‖v‖ ^ 2 = (s * |inner ℝ v (z 0)| + s * |inner ℝ v (z 0)|) ^ 2 := by
    rw [norm_sq_eq_inner_sq, hx1]
    have habs := sq_abs (inner ℝ v (z 0))
    linear_combination (-2 : ℝ) * habs - (2 * |inner ℝ v (z 0)| ^ 2) * two_mul_s_sq
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg v) hR).mp hsq)

/-- The hypotheses of M3j.1 and M3j.2 hold for `z`, `uc`, `al`, `κ = 1` and `η = 1`. -/
theorem m3j_hypotheses_satisfiable :
    (∀ i, ‖z i‖ ≤ 1) ∧ Separable z ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ IsMaxMarginDir z uc
      ∧ (0 : ℝ) < 1 ∧ (∀ i, 0 ≤ al i) ∧ uc = -∑ i, al i • z i
      ∧ (∀ i, al i * (-inner ℝ uc (z i) - margin z uc) = 0)
      ∧ (∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v uc = 0
          → 1 * ‖v‖ ≤ ∑ i, al i * |inner ℝ v (z i)|) :=
  ⟨norm_z_le, separable_z, one_pos, le_refl 1, uc_isMaxMarginDir, one_pos, al_nonneg, uc_rep,
    al_slack, kappa_one⟩

/-- **M3j.1 on the example.** -/
theorem cert_orth_bound (t : ℕ) :
    1 * margin z uc ^ 2 * ‖gdExp z (1 : ℝ) t - inner ℝ (gdExp z (1 : ℝ) t) uc • uc‖
      ≤ 2 * (∑ i, al i) * (margin z uc ^ 2 * Real.log ((2 : ℕ) : ℝ) + 3 * 1) :=
  m3j_1 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir al 1 one_pos
    al_nonneg uc_rep al_slack kappa_one t

/-- **M3j.2 on the example**: the `1 / log t` rate for the direction. -/
theorem cert_direction_rate (t : ℕ) (ht : 1 ≤ t) :
    1 * margin z uc ^ 2 * Real.log (1 + (1 : ℝ) * margin z uc ^ 2 / 4 * (t : ℝ))
        * ‖(‖gdExp z (1 : ℝ) t‖)⁻¹ • gdExp z (1 : ℝ) t - uc‖
      ≤ 4 * (∑ i, al i) * (margin z uc ^ 2 * Real.log ((2 : ℕ) : ℝ) + 3 * 1) :=
  m3j_2 z norm_z_le separable_z (1 : ℝ) one_pos (le_refl 1) uc uc_isMaxMarginDir al 1 one_pos
    al_nonneg uc_rep al_slack kappa_one t ht

end ImplicitBias.NonVacuityM3j
