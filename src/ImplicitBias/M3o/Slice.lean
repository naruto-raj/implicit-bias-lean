/-
# M3o proofs, part 2: the slices lie in one hyperplane (Step 3 of `docs/proof-M3o.md`)

Fix a sample index `j` and a separable dataset `z` that is exceptional at `j`. Then there is
`m₀ ≠ 0` such that every dataset `z'` that agrees with `z` outside `j` and is exceptional at
`j` satisfies `⟪m₀, z' j⟫ = -‖m₀‖²` (`slice_subset_hyperplane`).

* `m = -∑ β i • z i` does not involve `z j`, because `β j = 0`;
* two such points `m`, `m₀` (for `z'` and for `z`) satisfy `⟪m, m₀⟫ ≥ ‖m‖²` and
  `⟪m₀, m⟫ ≥ ‖m₀‖²` by condition (a), so `‖m - m₀‖² ≤ 0`;
* `m₀ ≠ 0` because `z` is separable.

No measure theory in this file.
-/
import ImplicitBias.M3o.Bad

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `⟪x, -∑ β i • z i⟫ = ∑ β i (-⟪x, z i⟫)`. -/
theorem inner_neg_sum_smul (β : Fin n → ℝ) (z : Fin n → V) (x : V) :
    inner ℝ x (-∑ i, β i • z i) = ∑ i, β i * (-inner ℝ x (z i)) := by
  rw [inner_neg_right, inner_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_neg]

/-- If `β` is in the simplex and `c ≤ -⟪x, z i⟫` wherever `β i ≠ 0`, then
`c ≤ ⟪x, -∑ β i • z i⟫`. -/
theorem le_inner_neg_sum_smul {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i) (hs : ∑ i, β i = 1)
    (z : Fin n → V) (x : V) {c : ℝ} (h : ∀ i, β i = 0 ∨ c ≤ -inner ℝ x (z i)) :
    c ≤ inner ℝ x (-∑ i, β i • z i) := by
  rw [inner_neg_sum_smul]
  have hc : ∑ i, β i * c = c := by rw [← Finset.sum_mul, hs, one_mul]
  refine le_trans (le_of_eq hc.symm) (Finset.sum_le_sum fun i _ => ?_)
  rcases h i with h0 | hle
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left hle (hβ i)

/-- **Step 3.** The exceptional datasets that agree with `z` outside `j` have their `j`-th
sample in one affine hyperplane `⟪m₀, x⟫ = -‖m₀‖²`, `m₀ ≠ 0`. -/
theorem slice_subset_hyperplane (z : Fin n → V) (j : Fin n) (hbad : IsBad z j)
    (hsep : Separable z) :
    ∃ m₀ : V, m₀ ≠ 0 ∧ ∀ z' : Fin n → V, (∀ k, k ≠ j → z' k = z k) → IsBad z' j →
      inner ℝ m₀ (z' j) = -‖m₀‖ ^ 2 := by
  obtain ⟨β₀, hβ₀, hs₀, hj₀, ha₀, _⟩ := hbad
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : V, m₀ = -∑ i, β₀ i • z i := ⟨_, rfl⟩
  rw [← hm₀] at ha₀
  refine ⟨m₀, ?_, ?_⟩
  · -- `m₀ ≠ 0` by separability
    obtain ⟨v, _, hvpos⟩ := exists_pos_margin z hsep
    intro h0
    have h1 : margin z v ≤ inner ℝ v (-∑ i, β₀ i • z i) :=
      le_inner_neg_sum_smul hβ₀ hs₀ z v (fun i => Or.inr (margin_le z v i))
    rw [← hm₀, h0, inner_zero_right] at h1
    exact absurd hvpos (not_lt.mpr h1)
  · intro z' hz' hbad'
    obtain ⟨β, hβ, hs, hj, ha, hb⟩ := hbad'
    have hsum : -∑ i, β i • z' i = -∑ i, β i • z i := by
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = j
      · rw [hi, hj, zero_smul, zero_smul]
      · rw [hz' i hi]
    obtain ⟨m, hm⟩ : ∃ m : V, m = -∑ i, β i • z i := ⟨_, rfl⟩
    rw [hsum, ← hm] at ha hb
    -- `‖m‖² ≤ ⟪m, m₀⟫`
    have h1 : ‖m‖ ^ 2 ≤ inner ℝ m (-∑ i, β₀ i • z i) := by
      refine le_inner_neg_sum_smul hβ₀ hs₀ z m (fun i => ?_)
      by_cases hi : i = j
      · left
        rw [hi]
        exact hj₀
      · right
        have h := ha i
        rw [hz' i hi] at h
        exact h
    -- `‖m₀‖² ≤ ⟪m₀, m⟫`
    have h2 : ‖m₀‖ ^ 2 ≤ inner ℝ m₀ (-∑ i, β i • z i) := by
      refine le_inner_neg_sum_smul hβ hs z m₀ (fun i => ?_)
      by_cases hi : i = j
      · left
        rw [hi]
        exact hj
      · right
        exact ha₀ i
    rw [← hm₀] at h1
    rw [← hm, real_inner_comm] at h2
    have hsq : ‖m - m₀‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      linarith
    have hzero : ‖m - m₀‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    have heq : m = m₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hzero))
    rw [heq] at hb
    linarith

end ImplicitBias
