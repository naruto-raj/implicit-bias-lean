/-
# M3l proofs, part 1: the loss is at least of order `1 / t` (M3l.0)

Paper plan: `docs/proof-M3l.md`, Steps 1 and 2.

* `exp b ≥ exp a · (1 + (b - a))` for each sample gives
  `R (w - η ∇R w) ≥ R w - η ‖∇R w‖²`, and `‖∇R w‖ ≤ R w`;
* `R (w 1) ≥ exp (-1)` because `‖w 1‖ ≤ 1`;
* induction: `γ² ≤ (γ² e + (4 + η γ²) s) · R (w (s + 1))`, using `(4 + η γ²) R ≤ 4` from M3c.0;
* `γ² e + (4 + η γ²) s ≤ 5 (s + 1)`.
-/
import ImplicitBias.Spec.M3l
import ImplicitBias.M3a.Descent
import ImplicitBias.M3a.Existence
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ImplicitBias

/-- One step of the induction for the lower bound, as a statement about real numbers. -/
theorem loss_lower_step {γ η A x y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hx : 0 < x) (hA : 0 ≤ A)
    (hxc : (4 + η * γ ^ 2) * x ≤ 4) (ih : γ ^ 2 ≤ A * x) (hy : x - η * x ^ 2 ≤ y) :
    γ ^ 2 ≤ (A + (4 + η * γ ^ 2)) * y := by
  have hηγ : 0 ≤ η * γ ^ 2 := mul_nonneg hη.le (sq_nonneg γ)
  have hK : 0 ≤ 4 + η * γ ^ 2 := add_nonneg (by norm_num) hηγ
  have hx1 : x ≤ 1 := by
    have h := mul_nonneg hηγ hx.le
    nlinarith [h, hxc]
  have h1 : 0 ≤ 1 - η * x := by
    have h := mul_nonneg (sub_nonneg.mpr hη1) hx.le
    nlinarith [h, hx1]
  have h2 : η * γ ^ 2 ≤ (4 + η * γ ^ 2) * (1 - η * x) := by
    have h := mul_le_mul_of_nonneg_left hxc hη.le
    nlinarith [h, hη1]
  have h3 : γ ^ 2 ≤ (A + (4 + η * γ ^ 2)) * (x - η * x ^ 2) := by
    have e : (A + (4 + η * γ ^ 2)) * (x - η * x ^ 2)
        = A * x * (1 - η * x) + (4 + η * γ ^ 2) * (1 - η * x) * x := by ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_right ih h1
    have a2 := mul_le_mul_of_nonneg_right h2 hx.le
    nlinarith [a1, a2]
  exact le_trans h3 (mul_le_mul_of_nonneg_left hy (add_nonneg hA hK))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- `⟪v, ∇R w⟫ = (1/n) ∑ exp ⟪w, z i⟫ · ⟪v, z i⟫`. -/
theorem inner_gradExpLoss_right (z : Fin n → V) (w v : V) :
    inner ℝ v (gradExpLoss z w)
      = (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ w (z i)) * inner ℝ v (z i) := by
  unfold gradExpLoss
  rw [real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right]

/-- A gradient step cannot lower the exponential loss by more than `η ‖∇R w‖²`. -/
theorem expLoss_sub_ge (z : Fin n → V) (η : ℝ) (w : V) :
    expLoss z w - η * ‖gradExpLoss z w‖ ^ 2 ≤ expLoss z (w - η • gradExpLoss z w) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (inner ℝ w (z i))
          - η * (Real.exp (inner ℝ w (z i)) * inner ℝ (gradExpLoss z w) (z i))
        ≤ Real.exp (inner ℝ (w - η • gradExpLoss z w) (z i)) := by
    intro i _
    have e : inner ℝ (w - η • gradExpLoss z w) (z i)
        = inner ℝ w (z i) + -(η * inner ℝ (gradExpLoss z w) (z i)) := by
      rw [inner_sub_left, real_inner_smul_left]
      ring
    rw [e, Real.exp_add]
    have h1 := Real.add_one_le_exp (-(η * inner ℝ (gradExpLoss z w) (z i)))
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (inner ℝ w (z i))).le
    refine le_trans (le_of_eq ?_) h2
    ring
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  have hg : ‖gradExpLoss z w‖ ^ 2
      = (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ w (z i)) * inner ℝ (gradExpLoss z w) (z i) := by
    rw [← real_inner_self_eq_norm_sq]
    exact inner_gradExpLoss_right z w (gradExpLoss z w)
  have h3 := mul_le_mul_of_nonneg_left hs hn
  rw [hg]
  unfold expLoss
  refine le_trans (le_of_eq ?_) h3
  ring

/-- The first iterate has norm at most one. -/
theorem norm_gdExp_one_le [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) : ‖gdExp z η (0 + 1)‖ ≤ 1 := by
  rw [gdExp_succ, gdExp_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hg := norm_gradExpLoss_le z hz 0
  rw [expLoss_zero] at hg
  exact le_trans (mul_le_mul hη1 hg (norm_nonneg _) zero_le_one) (le_of_eq (one_mul 1))

/-- The induction behind M3l.0: `γ² ≤ (γ² e + (4 + η γ²) s) · R (w (s + 1))`. -/
theorem loss_lower_gdExp [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (s : ℕ) :
    margin z u₀ ^ 2
      ≤ (margin z u₀ ^ 2 * Real.exp 1 + (4 + η * margin z u₀ ^ 2) * (s : ℝ))
          * expLoss z (gdExp z η (s + 1)) := by
  have hηγ : 0 ≤ η * margin z u₀ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  have hK : 0 ≤ 4 + η * margin z u₀ ^ 2 := add_nonneg (by norm_num) hηγ
  induction s with
  | zero =>
    have h1 := exp_neg_norm_le_expLoss z hz (gdExp z η (0 + 1))
    have hw := norm_gdExp_one_le z hz hη hη1
    have h2 : Real.exp (-1) ≤ Real.exp (-‖gdExp z η (0 + 1)‖) :=
      Real.exp_le_exp.mpr (neg_le_neg hw)
    have h3 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h1) (Real.exp_pos 1).le
    rw [h3] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (margin z u₀))
    rw [Nat.cast_zero, mul_zero, add_zero]
    refine le_trans (le_of_eq ?_) (le_trans h5 (le_of_eq ?_))
    · ring
    · ring
  | succ s ih =>
    have hx : 0 < expLoss z (gdExp z η (s + 1)) := expLoss_pos z _
    have hA : 0 ≤ margin z u₀ ^ 2 * Real.exp 1 + (4 + η * margin z u₀ ^ 2) * (s : ℝ) :=
      add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos 1).le)
        (mul_nonneg hK (Nat.cast_nonneg s))
    have hxc : (4 + η * margin z u₀ ^ 2) * expLoss z (gdExp z η (s + 1)) ≤ 4 := by
      have h := one_add_mul_expLoss_gdExp_le z hz hu₀ hγ hη hη1 (s + 1)
      rw [Nat.cast_add, Nat.cast_one] at h
      have hcs : 0 ≤ η * margin z u₀ ^ 2 * (s : ℝ) * expLoss z (gdExp z η (s + 1)) :=
        mul_nonneg (mul_nonneg hηγ (Nat.cast_nonneg s)) hx.le
      nlinarith [h, hcs]
    have hy : expLoss z (gdExp z η (s + 1)) - η * expLoss z (gdExp z η (s + 1)) ^ 2
        ≤ expLoss z (gdExp z η (s + 1 + 1)) := by
      have hstep := expLoss_sub_ge z η (gdExp z η (s + 1))
      rw [← gdExp_succ] at hstep
      have hG := norm_gradExpLoss_le z hz (gdExp z η (s + 1))
      have hsq := pow_le_pow_left₀ (norm_nonneg (gradExpLoss z (gdExp z η (s + 1)))) hG 2
      have hm := mul_le_mul_of_nonneg_left hsq hη.le
      linarith
    have key := loss_lower_step hη hη1 hx hA hxc ih hy
    rw [Nat.cast_add, Nat.cast_one]
    refine le_trans key (le_of_eq ?_)
    ring

/-- **M3l.0 is proved.** -/
theorem m3l_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3l_0 z :=
  fun hz hsep η hη hη1 u₀ hu₀ t ht => by
    obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
    have hγ1 := margin_le_one z hz hu₀
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h := loss_lower_gdExp z hz hu₀ hγ hη hη1 s
    have hγ2 : margin z u₀ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
    have he : margin z u₀ ^ 2 * Real.exp 1 ≤ 3 :=
      le_trans (mul_le_mul hγ2 Real.exp_one_lt_three.le (Real.exp_pos 1).le zero_le_one)
        (le_of_eq (one_mul 3))
    have hK5 : 4 + η * margin z u₀ ^ 2 ≤ 5 := by
      have h' := mul_le_mul hη1 hγ2 (sq_nonneg (margin z u₀)) zero_le_one
      linarith
    have hs := mul_le_mul_of_nonneg_right hK5 (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))
    have hA5 : margin z u₀ ^ 2 * Real.exp 1 + (4 + η * margin z u₀ ^ 2) * (s : ℝ)
        ≤ 5 * ((s : ℝ) + 1) := by linarith
    rw [Nat.cast_add, Nat.cast_one]
    exact le_trans h (mul_le_mul_of_nonneg_right hA5 (expLoss_pos z _).le)

end ImplicitBias
