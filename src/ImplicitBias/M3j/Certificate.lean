/-
# M3j proofs, part 1: a dual certificate proves max-margin (M3j.0)

With `u₀ = -∑ α i • z i`: `⟪u, u₀⟫ = -∑ α i ⟪u, z i⟫` for every `u`. Taking `u = u₀` and using
`α i (-⟪u₀, z i⟫ - margin u₀) = 0` gives `(∑ α) · margin u₀ = 1`. For `‖u‖ ≤ 1`,
`(∑ α) · margin u ≤ -∑ α i ⟪u, z i⟫ = ⟪u, u₀⟫ ≤ 1`. Since `∑ α > 0`, `margin u ≤ margin u₀`.
-/
import ImplicitBias.Spec.M3j
import ImplicitBias.M3a.Margin

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem sum_mul_neg (α x : Fin n → ℝ) : ∑ i, α i * (-x i) = -∑ i, α i * x i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- With `u₀ = -∑ α i • z i`: `⟪u, u₀⟫ = -∑ α i ⟪u, z i⟫`. -/
theorem inner_cert (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ} (hrep : u₀ = -∑ i, α i • z i)
    (u : V) : inner ℝ u u₀ = -∑ i, α i * inner ℝ u (z i) := by
  rw [hrep, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right]

/-- With a certificate, `(∑ α) · margin u₀ = 1`. -/
theorem sum_mul_margin_cert [NeZero n] (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hunit : ‖u₀‖ = 1) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) :
    (∑ i, α i) * margin z u₀ = 1 := by
  have h1 := inner_cert z hrep u₀
  rw [real_inner_self_eq_norm_sq, hunit, one_pow, ← sum_mul_neg] at h1
  have hsum : ∑ i, α i * (-inner ℝ u₀ (z i)) = (∑ i, α i) * margin z u₀ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by linear_combination hsl i)
  rw [← hsum]
  exact h1.symm

/-- **M3j.0 is proved.** -/
theorem m3j_0 [NeZero n] (z : Fin n → V) : M3j_0 z := by
  unfold M3j_0
  intro u₀ α hunit hα hrep hsl
  have hAm := sum_mul_margin_cert z hunit hrep hsl
  have hA0 : 0 ≤ ∑ i, α i := Finset.sum_nonneg (fun i _ => hα i)
  have hAne : (∑ i, α i) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hAm
    exact zero_ne_one hAm
  have hA : 0 < ∑ i, α i := lt_of_le_of_ne hA0 (Ne.symm hAne)
  unfold IsMaxMarginDir
  refine ⟨hunit, fun u hu => ?_⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      α i * margin z u ≤ α i * (-inner ℝ u (z i)) :=
    fun i _ => mul_le_mul_of_nonneg_left (margin_le z u i) (hα i)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, sum_mul_neg, ← inner_cert z hrep u] at hsum
  have hcs := real_inner_le_norm u u₀
  rw [hunit, mul_one] at hcs
  have key : (∑ i, α i) * margin z u ≤ (∑ i, α i) * margin z u₀ := by
    rw [hAm]
    linarith
  exact le_of_mul_le_mul_left key hA

end ImplicitBias
