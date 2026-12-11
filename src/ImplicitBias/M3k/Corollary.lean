/-
# M3k corollary: the direction rate of M3j.2 without the weights as a hypothesis

Not a new specification: both theorems below are consequences of the frozen statements
M3j.2, M3k.0 and M3k.1.

* `direction_rate_of_cert`: M3j.2 with `∑ α` replaced by `1 / margin` (M3k.1), i.e.
  `κ γ³ ℓ_t ‖ŵ_t - u₀‖ ≤ 4 (γ² log n + 3 η)`.
* `exists_cert_direction_rate`: on separable data a certificate `α` exists (M3k.0), and for
  every `κ > 0` that satisfies the third condition of M3j for this `α` the rate holds.

The constant `κ` is still a hypothesis: it refers to the weights `α` and can fail to exist.
-/
import ImplicitBias.M3j.Ray
import ImplicitBias.M3k.Duality

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- M3j.2 with the sum of the weights eliminated by M3k.1. -/
theorem direction_rate_of_cert [FiniteDimensional ℝ V] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ} {κ : ℝ} (hκ : 0 < κ) (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hκv : ∀ v : V, inner ℝ v u₀ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (z i)|)
    (t : ℕ) (ht : 1 ≤ t) :
    κ * margin z u₀ ^ 3 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
        * ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀‖
      ≤ 4 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) := by
  have h := m3j_2 z hz hsep η hη hη1 u₀ hu₀ α κ hκ hα hrep hsl hκv t ht
  have hA := sum_mul_margin_cert z hu₀.1 hrep hsl
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have h' := mul_le_mul_of_nonneg_left h hγ.le
  have e : margin z u₀ * (4 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η))
      = 4 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) * ((∑ i, α i) * margin z u₀) := by
    ring
  rw [e, hA, mul_one] at h'
  refine le_trans (le_of_eq ?_) h'
  ring

/-- On separable data a dual certificate exists, and the `1 / log t` direction rate holds
for every `κ > 0` satisfying the third certificate condition for it. -/
theorem exists_cert_direction_rate [FiniteDimensional ℝ V] (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) :
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ u₀ = -∑ i, α i • z i ∧
      (∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
      ∀ κ : ℝ, 0 < κ →
        (∀ v : V, inner ℝ v u₀ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (z i)|) →
        ∀ t : ℕ, 1 ≤ t →
          κ * margin z u₀ ^ 3 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
              * ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀‖
            ≤ 4 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) := by
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  exact ⟨α, hα, hrep, hsl, fun κ hκ hκv t ht =>
    direction_rate_of_cert z hz hsep hη hη1 hu₀ hκ hα hrep hsl hκv t ht⟩

end ImplicitBias
