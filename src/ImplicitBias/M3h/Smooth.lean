/-
# M3h proofs, part 1: smoothness of the logistic loss (M3h.2) and of sums (M3h.3)
-/
import ImplicitBias.Spec.M3h
import ImplicitBias.M3e.Smooth

namespace ImplicitBias

/-- **M3h.2.** The logistic loss is smooth on the whole line with `β = 1/4`: this is the
quadratic upper bound `logi_le_add_sq` of M3e. -/
theorem m3h_2 : M3h_2 := by
  unfold M3h_2
  intro s δ
  have h := logi_le_add_sq s (s + δ)
  have e : s + δ - s = δ := by ring
  rw [e] at h
  show logi (s + δ) ≤ logi s + sigm s * δ + 1 / 4 / 2 * δ ^ 2
  nlinarith [h]

/-- **M3h.3.** The smoothness condition is closed under sums. -/
theorem m3h_3 : M3h_3 := by
  unfold M3h_3
  intro φ₁ φ₁' φ₂ φ₂' β₁ β₂ h₁ h₂ s δ
  have a₁ := h₁ s δ
  have a₂ := h₂ s δ
  nlinarith [a₁, a₂]

end ImplicitBias
