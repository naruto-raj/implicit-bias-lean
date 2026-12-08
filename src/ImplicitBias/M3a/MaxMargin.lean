/-
# M3a proofs, part 2: consequences of being a max-margin direction

Towards Lemma A of `docs/proof-M3a.md`. Throughout, `u₀` is a max-margin direction and
`margin z u₀` plays the role of `γ`.
-/
import ImplicitBias.M3a.Margin

open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The zero vector has margin at most zero. -/
theorem margin_zero_le (z : Fin n → V) : margin z 0 ≤ 0 := by
  have h := margin_le z 0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  rw [inner_zero_left, neg_zero] at h
  exact h

/-- `m(w) ≤ γ ‖w‖` for every `w`, where `γ` is the margin of a max-margin direction. -/
theorem margin_le_mul_norm (z : Fin n → V) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (w : V) :
    margin z w ≤ margin z u₀ * ‖w‖ := by
  obtain ⟨_, hmax⟩ := hu₀
  by_cases hw : w = 0
  · subst hw
    rw [norm_zero, mul_zero]
    exact margin_zero_le z
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hunit : ‖(‖w‖⁻¹ • w)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have h1 : margin z (‖w‖⁻¹ • w) ≤ margin z u₀ := hmax _ hunit.le
    have h2 : ‖w‖⁻¹ * margin z w ≤ margin z (‖w‖⁻¹ • w) :=
      mul_margin_le_margin_smul z w (inv_nonneg.mpr hpos.le)
    have h3 : ‖w‖⁻¹ * margin z w ≤ margin z u₀ := le_trans h2 h1
    have h4 : ‖w‖ * (‖w‖⁻¹ * margin z w) ≤ ‖w‖ * margin z u₀ :=
      mul_le_mul_of_nonneg_left h3 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h4
    linarith

/-- If `u` has margin at least `γ - ε`, then `2γ - ε ≤ γ ‖u + u₀‖`.
This is the midpoint step of Lemma A, written without division. -/
theorem two_mul_margin_sub_le (z : Fin n → V) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    {u : V} {ε : ℝ} (h : margin z u₀ - ε ≤ margin z u) :
    2 * margin z u₀ - ε ≤ margin z u₀ * ‖u + u₀‖ := by
  have h1 := margin_add_le z u u₀
  have h2 := margin_le_mul_norm z hu₀ (u + u₀)
  linarith

end ImplicitBias
