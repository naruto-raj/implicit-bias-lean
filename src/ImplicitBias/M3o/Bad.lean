/-
# M3o proofs, part 1: the exceptional datasets (Steps 1 and 6 of `docs/proof-M3o.md`)

`IsBad z j`: there is `β` in the standard simplex with `β j = 0` such that, with
`m = -∑ β i • z i`,

    (a)  ‖m‖² ≤ -⟪m, z k⟫ for every `k`,        (b)  -⟪m, z j⟫ = ‖m‖².

* `isBad_of_cert_zero`: if `z` is separable, `α` is a dual certificate of the max-margin
  direction `u₀`, and `j` is a support vector with `α j = 0`, then `IsBad z j`
  (take `β = γ α`, so that `m = γ u₀`);
* `cert_pos_of_not_isBad`: hence, if `IsBad z j` holds for no `j`, every dual certificate
  is positive on every support vector.

No measure theory in this file.
-/
import ImplicitBias.Spec.M3m
import ImplicitBias.M3a.Existence
import ImplicitBias.M3j.Certificate

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The dataset `z` is exceptional at the sample `j`. -/
def IsBad (z : Fin n → V) (j : Fin n) : Prop :=
  ∃ β : Fin n → ℝ, (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1 ∧ β j = 0
    ∧ (∀ k, ‖-∑ i, β i • z i‖ ^ 2 ≤ -inner ℝ (-∑ i, β i • z i) (z k))
    ∧ -inner ℝ (-∑ i, β i • z i) (z j) = ‖-∑ i, β i • z i‖ ^ 2

/-- **Step 1.** A support vector with weight zero in some dual certificate makes the dataset
exceptional. -/
theorem isBad_of_cert_zero (z : Fin n → V) (hsep : Separable z) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {j : Fin n}
    (hj : IsSupportVector z u₀ j) (hαj : α j = 0) : IsBad z j := by
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ0 : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hsum0 := sum_mul_margin_cert z hu₀.1 hrep hsl
  have hj0 : -inner ℝ u₀ (z j) = margin z u₀ := hj
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = margin z u₀ := ⟨_, rfl⟩
  rw [← hγdef] at hγ0 hsum0 hj0
  have hm : -∑ i, (γ * α i) • z i = γ • u₀ := by
    have h1 : ∑ i, (γ * α i) • z i = γ • ∑ i, α i • z i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_smul γ (α i) (z i)).symm
    rw [h1, ← smul_neg, ← hrep]
  have hn : ‖γ • u₀‖ ^ 2 = γ ^ 2 := by
    rw [norm_smul, hu₀.1, mul_one, Real.norm_eq_abs, abs_of_pos hγ0]
  have hin : ∀ k, inner ℝ (γ • u₀) (z k) = γ * inner ℝ u₀ (z k) :=
    fun k => real_inner_smul_left u₀ (z k) γ
  unfold IsBad
  refine ⟨fun k => γ * α k, fun k => ?_, ?_, ?_, fun k => ?_, ?_⟩
  · show 0 ≤ γ * α k
    exact mul_nonneg hγ0.le (hα k)
  · show ∑ k, γ * α k = 1
    rw [← Finset.mul_sum, mul_comm]
    exact hsum0
  · show γ * α j = 0
    rw [hαj, mul_zero]
  · show ‖-∑ i, (γ * α i) • z i‖ ^ 2 ≤ -inner ℝ (-∑ i, (γ * α i) • z i) (z k)
    rw [hm, hn, hin k]
    have hk := margin_le z u₀ k
    rw [← hγdef] at hk
    nlinarith [mul_le_mul_of_nonneg_left hk hγ0.le]
  · show -inner ℝ (-∑ i, (γ * α i) • z i) (z j) = ‖-∑ i, (γ * α i) • z i‖ ^ 2
    rw [hm, hn, hin j]
    have h := congrArg (fun r => γ * r) hj0
    have h' : γ * -inner ℝ u₀ (z j) = γ * γ := h
    linarith [h']

/-- **Step 6.** If the dataset is exceptional at no sample, every dual certificate is
positive on every support vector. -/
theorem cert_pos_of_not_isBad (z : Fin n → V) (hbad : ∀ j, ¬ IsBad z j) (hsep : Separable z)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) (i : Fin n)
    (hi : IsSupportVector z u₀ i) : 0 < α i :=
  lt_of_le_of_ne (hα i)
    (fun h0 => hbad i (isBad_of_cert_zero z hsep hu₀ hα hrep hsl hi h0.symm))

end ImplicitBias
