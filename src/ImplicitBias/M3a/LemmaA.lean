/-
# M3a proofs, part 3: Lemma A and uniqueness of the max-margin direction

Lemma A of `docs/proof-M3a.md`: a unit vector whose margin is within `ε` of the best
margin `γ` is within `√(4ε/γ)` of the max-margin direction. Stated without division
as `γ * ‖u - u₀‖² ≤ 4ε`.
-/
import ImplicitBias.M3a.MaxMargin

open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **Lemma A.** If `u` is a unit vector with `γ - ε ≤ m(u)`, then `γ ‖u - u₀‖² ≤ 4ε`. -/
theorem mul_norm_sub_sq_le (z : Fin n → V) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    {u : V} (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : margin z u₀ - ε ≤ margin z u) :
    margin z u₀ * ‖u - u₀‖ ^ 2 ≤ 4 * ε := by
  have hmid := two_mul_margin_sub_le z hu₀ h
  obtain ⟨hn₀, _⟩ := hu₀
  have hadd := norm_add_sq_real u u₀
  have hsub := norm_sub_sq_real u u₀
  rw [hu, hn₀] at hadd hsub
  have hd : ‖u - u₀‖ ^ 2 = 4 - ‖u + u₀‖ ^ 2 := by linarith
  have hs0 : 0 ≤ ‖u + u₀‖ := norm_nonneg _
  have hs2 : ‖u + u₀‖ ≤ 2 := by
    have := norm_add_le u u₀
    rw [hu, hn₀] at this
    linarith
  rw [hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hmid) (add_nonneg zero_le_two hs0),
    mul_nonneg hε (sub_nonneg.mpr hs2)]

/-- A max-margin direction with positive margin is unique. -/
theorem IsMaxMarginDir.eq_of_pos (z : Fin n → V) {u₀ u₁ : V} (h₀ : IsMaxMarginDir z u₀)
    (h₁ : IsMaxMarginDir z u₁) (hγ : 0 < margin z u₀) : u₁ = u₀ := by
  have h₀' := h₀
  have h₁' := h₁
  obtain ⟨hn₀, _⟩ := h₀'
  obtain ⟨hn₁, hmax₁⟩ := h₁'
  have hle : margin z u₀ ≤ margin z u₁ := hmax₁ u₀ hn₀.le
  have hA := mul_norm_sub_sq_le z h₀ hn₁ (le_refl (0 : ℝ)) (by linarith)
  have hsq : ‖u₁ - u₀‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖u₁ - u₀‖]
  have hzero : ‖u₁ - u₀‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  have hnorm : ‖u₁ - u₀‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u₁ - u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end ImplicitBias
