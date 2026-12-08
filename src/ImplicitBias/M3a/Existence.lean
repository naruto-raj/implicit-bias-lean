/-
# M3a proofs, part 4: the max-margin direction exists (and is unique)

On separable data the margin is positive somewhere on the unit ball. The margin is
continuous and the unit ball of a finite-dimensional space is compact, so the margin
attains its maximum there; the maximiser must have norm exactly one. Together with
part 3 this proves the statement M3a.1 of `ImplicitBias/Spec/M3a.lean`.
-/
import ImplicitBias.M3a.LemmaA

open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- A number is strictly below the margin iff it is strictly below every `-⟪w, z i⟫`. -/
theorem lt_margin_iff (z : Fin n → V) (w : V) (a : ℝ) :
    a < margin z w ↔ ∀ i, a < -⟪w, z i⟫ := by
  constructor
  · intro h i
    exact lt_of_lt_of_le h (margin_le z w i)
  · intro h
    unfold margin
    exact (Finset.lt_inf'_iff _).mpr fun i _ => h i

/-- The margin is a continuous function of `w`. -/
theorem continuous_margin (z : Fin n → V) : Continuous (margin z) :=
  Continuous.finset_inf'_apply _ fun _ _ => (continuous_id.inner continuous_const).neg

/-- On separable data some vector of norm at most one has positive margin. -/
theorem exists_pos_margin (z : Fin n → V) (hsep : Separable z) :
    ∃ u : V, ‖u‖ ≤ 1 ∧ 0 < margin z u := by
  obtain ⟨u, hu⟩ := hsep
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h := hu ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    rw [inner_zero_left] at h
    exact lt_irrefl 0 h
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hunit : ‖(‖u‖⁻¹ • u)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  refine ⟨‖u‖⁻¹ • u, hunit.le, ?_⟩
  rw [lt_margin_iff]
  intro i
  rw [real_inner_smul_left]
  have h := mul_pos (inv_pos.mpr hpos) (neg_pos.mpr (hu i))
  rw [mul_neg] at h
  exact h

variable [FiniteDimensional ℝ V]

/-- On separable data a max-margin direction exists, and its margin is positive. -/
theorem exists_isMaxMarginDir (z : Fin n → V) (hsep : Separable z) :
    ∃ u₀ : V, IsMaxMarginDir z u₀ ∧ 0 < margin z u₀ := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hcpt : IsCompact (Metric.closedBall (0 : V) 1) := isCompact_closedBall 0 1
  have hne : (Metric.closedBall (0 : V) 1).Nonempty := ⟨0, by simp⟩
  obtain ⟨u, hu, humax⟩ := hcpt.exists_isMaxOn hne (continuous_margin z).continuousOn
  have hu1 : ‖u‖ ≤ 1 := by simpa using hu
  have hmax : ∀ w : V, ‖w‖ ≤ 1 → margin z w ≤ margin z u := fun w hw =>
    isMaxOn_iff.mp humax w (by simpa using hw)
  have hγ : 0 < margin z u := lt_of_lt_of_le hvpos (hmax v hv1)
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hγ
    exact absurd hγ (not_lt.mpr (margin_zero_le z))
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hunit : ‖(‖u‖⁻¹ • u)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have h1 : margin z (‖u‖⁻¹ • u) ≤ margin z u := hmax _ hunit.le
  have h2 : ‖u‖⁻¹ * margin z u ≤ margin z (‖u‖⁻¹ • u) :=
    mul_margin_le_margin_smul z u (inv_nonneg.mpr hpos.le)
  have h3 : ‖u‖⁻¹ * margin z u ≤ 1 * margin z u := by linarith
  have h4 : ‖u‖⁻¹ ≤ 1 := le_of_mul_le_mul_right h3 hγ
  have h5 : ‖u‖ * ‖u‖⁻¹ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left h4 hpos.le
  rw [mul_inv_cancel₀ hpos.ne', mul_one] at h5
  refine ⟨u, ?_, hγ⟩
  exact And.intro (le_antisymm hu1 h5) hmax

/-- **M3a.1, proved.** On separable data the max-margin direction exists and is unique.
(Same statement as `existsUnique_isMaxMarginDir` in the spec file.) -/
theorem existsUnique_isMaxMarginDir_proved (z : Fin n → V) (hsep : Separable z) :
    ∃! u₀ : V, IsMaxMarginDir z u₀ := by
  obtain ⟨u₀, h₀, hγ⟩ := exists_isMaxMarginDir z hsep
  exact ⟨u₀, h₀, fun u₁ h₁ => IsMaxMarginDir.eq_of_pos z h₀ h₁ hγ⟩

end ImplicitBias
