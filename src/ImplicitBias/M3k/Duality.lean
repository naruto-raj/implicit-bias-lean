/-
# M3k proofs: the dual certificate exists (M3k.0, M3k.1)

Paper proof: `docs/proof-M3k.md`. Let `p` be the point of smallest norm among the convex
combinations `-∑ l i • z i` (weights `l i ≥ 0`, `∑ l = 1`). The nearest-point inequality
gives `‖p‖² ≤ -⟪p, z i⟫` for all `i`. With `γ = margin z u₀`:
`γ ≤ ⟪u₀, p⟫ ≤ ‖p‖` (average of `-⟪u₀, z i⟫ ≥ γ`, then Cauchy–Schwarz), and `‖p‖ ≤ γ`
(the unit vector `p/‖p‖` has margin at least `‖p‖`). So `⟪u₀, p⟫ = ‖p‖ = γ`, which forces
`p = γ • u₀`, and `α = l/γ` is a certificate. No finite-dimensionality is used.
-/
import ImplicitBias.Spec.M3k
import ImplicitBias.M3a.Existence
import ImplicitBias.M3j.Certificate
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The weighted combination `-∑ l i • z i`. -/
noncomputable def wsum (z : Fin n → V) (l : Fin n → ℝ) : V := -∑ i, l i • z i

theorem isLinearMap_wsum (z : Fin n → V) : IsLinearMap ℝ (wsum z) where
  map_add l m := by
    simp only [wsum, Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]
  map_smul c l := by
    unfold wsum
    rw [smul_neg, Finset.smul_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem continuous_wsum (z : Fin n → V) : Continuous (wsum z) := by
  have h : Continuous fun l : Fin n → ℝ => -∑ i, l i • z i :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const).neg
  exact h

theorem wsum_single (z : Fin n → V) (i : Fin n) : wsum z (Pi.single i 1) = -z i := by
  unfold wsum
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

-- `stdSimplex` and its lemmas are marked deprecated in the pinned Mathlib (they still work).
set_option linter.deprecated false in
/-- The point of smallest norm among the convex combinations of the `-z i`: weights `l` and
the point `p = -∑ l i • z i` with `‖p‖² ≤ -⟪p, z i⟫` for every `i`. -/
theorem exists_min_norm_comb [NeZero n] (z : Fin n → V) :
    ∃ (l : Fin n → ℝ) (p : V), (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧ p = -∑ i, l i • z i ∧
      ∀ i, ‖p‖ ^ 2 ≤ -inner ℝ p (z i) := by
  have hK : IsCompact (wsum z '' stdSimplex ℝ (Fin n)) :=
    (isCompact_stdSimplex ℝ (Fin n)).image (continuous_wsum z)
  have hC : Convex ℝ (wsum z '' stdSimplex ℝ (Fin n)) :=
    (convex_stdSimplex ℝ (Fin n)).is_linear_image (isLinearMap_wsum z)
  have hmem : ∀ i : Fin n, -z i ∈ wsum z '' stdSimplex ℝ (Fin n) := fun i =>
    ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, wsum_single z i⟩
  have hne : (wsum z '' stdSimplex ℝ (Fin n)).Nonempty :=
    ⟨_, hmem ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hC 0
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hC hp).mp hmin
  obtain ⟨l, hl, hlp⟩ := hp
  refine ⟨l, p, hl.1, hl.2, hlp.symm, fun i => ?_⟩
  have h := hproj (-z i) (hmem i)
  rw [zero_sub, inner_neg_left, inner_sub_right, inner_neg_right,
    real_inner_self_eq_norm_sq] at h
  linarith

/-- **M3k.0 is proved.** -/
theorem m3k_0 [NeZero n] (z : Fin n → V) : M3k_0 z := by
  unfold M3k_0
  intro hsep u₀ hu₀
  obtain ⟨hunit, hmax⟩ := hu₀
  obtain ⟨l, p, hl0, hl1, hp, hmin⟩ := exists_min_norm_comb z
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hmax v hv1)
  have hip : inner ℝ u₀ p = -∑ i, l i * inner ℝ u₀ (z i) := inner_cert z hp u₀
  -- `γ ≤ ⟪u₀, p⟫`
  have h2 : margin z u₀ ≤ inner ℝ u₀ p := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        l i * margin z u₀ ≤ l i * (-inner ℝ u₀ (z i)) :=
      fun i _ => mul_le_mul_of_nonneg_left (margin_le z u₀ i) (hl0 i)
    have hs := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul, hl1, one_mul, sum_mul_neg, ← hip] at hs
    exact hs
  -- `⟪u₀, p⟫ ≤ ‖p‖`
  have h3 : inner ℝ u₀ p ≤ ‖p‖ := by
    have h := real_inner_le_norm u₀ p
    rw [hunit, one_mul] at h
    exact h
  have hp0 : 0 < ‖p‖ := lt_of_lt_of_le hγ (le_trans h2 h3)
  -- `‖p‖ ≤ γ`
  have h4 : ‖p‖ ≤ margin z u₀ := by
    have hun : ‖(‖p‖⁻¹ • p)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
    refine le_trans ?_ (hmax _ hun.le)
    rw [le_margin_iff]
    intro i
    rw [real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_left (hmin i) (inv_nonneg.mpr hp0.le)
    have e : ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]
    rw [e, mul_neg] at h
    linarith
  have hγp : ‖p‖ = margin z u₀ := le_antisymm h4 (le_trans h2 h3)
  have hin : inner ℝ u₀ p = margin z u₀ := le_antisymm (le_trans h3 hγp.le) h2
  -- equality in Cauchy–Schwarz: `p = γ • u₀`
  have hpu : p = margin z u₀ • u₀ := by
    have e1 : inner ℝ p (margin z u₀ • u₀) = margin z u₀ * margin z u₀ := by
      rw [real_inner_smul_right, real_inner_comm, hin]
    have e2 : ‖margin z u₀ • u₀‖ = margin z u₀ := by
      rw [norm_smul, hunit, mul_one, Real.norm_eq_abs, abs_of_pos hγ]
    have hz : ‖p - margin z u₀ • u₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, e1, e2, hγp]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz))
  have hrep : -∑ i, ((margin z u₀)⁻¹ * l i) • z i = (margin z u₀)⁻¹ • p := by
    rw [hp, smul_neg, Finset.smul_sum]
    refine neg_inj.mpr (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_smul]
  refine ⟨fun i => (margin z u₀)⁻¹ * l i,
    fun i => mul_nonneg (inv_nonneg.mpr hγ.le) (hl0 i), ?_, fun i => ?_⟩
  · show u₀ = -∑ i, ((margin z u₀)⁻¹ * l i) • z i
    rw [hrep, hpu, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  · show (margin z u₀)⁻¹ * l i * (-inner ℝ u₀ (z i) - margin z u₀) = 0
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ l j * (-inner ℝ u₀ (z j) - margin z u₀) :=
      fun j _ => mul_nonneg (hl0 j) (sub_nonneg.mpr (margin_le z u₀ j))
    have hsum : ∑ j, l j * (-inner ℝ u₀ (z j) - margin z u₀) = 0 := by
      have e : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          l j * (-inner ℝ u₀ (z j) - margin z u₀)
            = l j * (-inner ℝ u₀ (z j)) - l j * margin z u₀ := fun j _ => by ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, sum_mul_neg, ← hip,
        ← Finset.sum_mul, hl1, one_mul, hin, sub_self]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
    rw [mul_assoc, hi, mul_zero]

/-- **M3k.1 is proved** (this is `sum_mul_margin_cert` from M3j). -/
theorem m3k_1 [NeZero n] (z : Fin n → V) : M3k_1 z := by
  unfold M3k_1
  intro u₀ α hunit hrep hsl
  exact sum_mul_margin_cert z hunit hrep hsl

end ImplicitBias
