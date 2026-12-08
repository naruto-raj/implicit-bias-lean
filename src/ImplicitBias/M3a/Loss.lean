/-
# M3a proofs, part 5: basic estimates for the exponential loss

Write `R w = expLoss z w` and `G w = gradExpLoss z w`. This file proves the estimates on
which the convergence argument rests (all for `‖z i‖ ≤ 1` where stated):

* `0 < R w`, `R 0 = 1`;
* `‖G w‖ ≤ R w`  and  `γ R w ≤ -⟪u, G w⟫` with `γ = margin z u`  (Lemma B of the paper proof);
* `-log (n R w) ≤ margin z w`  and  `exp (-‖w‖) ≤ R w`;
* `R (w + v) ≤ R w + ⟪G w, v⟫ + ¾ ‖v‖² R w` for `‖v‖ ≤ 1`  (replaces Lemma C).

The last estimate uses `exp s ≤ 1 + s + ¾ s²` for `|s| ≤ 1` (a Taylor bound from Mathlib)
instead of Hoeffding's lemma; the constant `¾` in place of `½` changes nothing downstream.
-/
import ImplicitBias.M3a.Existence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ImplicitBias

/-- `exp s ≤ 1 + s + ¾ s²` for `|s| ≤ 1`. -/
theorem exp_le_one_add_add_sq {s : ℝ} (hs : |s| ≤ 1) : Real.exp s ≤ 1 + s + 3 / 4 * s ^ 2 := by
  have h := Real.exp_bound hs (n := 2) (by norm_num)
  have h2 := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  nlinarith [sq_abs s, h2]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The loss is positive. -/
theorem expLoss_pos [NeZero n] (z : Fin n → V) (w : V) : 0 < expLoss z w := by
  unfold expLoss
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : 0 < ∑ i : Fin n, Real.exp (inner ℝ w (z i)) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _)
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  exact mul_pos (inv_pos.mpr hn) hs

/-- The loss at `0` is `1`. -/
theorem expLoss_zero [NeZero n] (z : Fin n → V) : expLoss z 0 = 1 := by
  unfold expLoss
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [hn]

/-- `n R w` is the plain sum of exponentials. -/
theorem natCast_mul_expLoss [NeZero n] (z : Fin n → V) (w : V) :
    (n : ℝ) * expLoss z w = ∑ i, Real.exp (inner ℝ w (z i)) := by
  unfold expLoss
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- **Lemma B, upper half.** `‖G w‖ ≤ R w`. -/
theorem norm_gradExpLoss_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w : V) :
    ‖gradExpLoss z w‖ ≤ expLoss z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  unfold gradExpLoss expLoss
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ?_ hn
  calc ‖∑ i, Real.exp (inner ℝ w (z i)) • z i‖
      ≤ ∑ i, ‖Real.exp (inner ℝ w (z i)) • z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.exp (inner ℝ w (z i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (inner ℝ w (z i)) * ‖z i‖
            ≤ Real.exp (inner ℝ w (z i)) * 1 :=
              mul_le_mul_of_nonneg_left (hz i) (Real.exp_pos _).le
          _ = Real.exp (inner ℝ w (z i)) := mul_one _

/-- **Lemma B, lower half.** `margin z u * R w ≤ -⟪u, G w⟫` for every `u`. -/
theorem margin_mul_expLoss_le [NeZero n] (z : Fin n → V) (u w : V) :
    margin z u * expLoss z w ≤ -inner ℝ u (gradExpLoss z w) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      margin z u * Real.exp (inner ℝ w (z i))
        ≤ -inner ℝ u (Real.exp (inner ℝ w (z i)) • z i) := by
    intro i _
    rw [real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left (margin_le z u i) (Real.exp_pos (inner ℝ w (z i))).le]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  unfold gradExpLoss expLoss
  rw [real_inner_smul_right, inner_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-- **Lemma B, lower half, as a norm bound.** `γ R w ≤ ‖G w‖`. -/
theorem margin_mul_expLoss_le_norm [NeZero n] (z : Fin n → V) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (w : V) :
    margin z u₀ * expLoss z w ≤ ‖gradExpLoss z w‖ := by
  have h1 := margin_mul_expLoss_le z u₀ w
  have h2 := abs_real_inner_le_norm u₀ (gradExpLoss z w)
  have h3 := neg_abs_le (inner ℝ u₀ (gradExpLoss z w))
  obtain ⟨hnorm, _⟩ := hu₀
  rw [hnorm, one_mul] at h2
  linarith

/-- The margin is at least `-log (n R w)`. -/
theorem neg_log_le_margin [NeZero n] (z : Fin n → V) (w : V) :
    -Real.log ((n : ℝ) * expLoss z w) ≤ margin z w := by
  rw [le_margin_iff, natCast_mul_expLoss]
  intro i
  have hle : Real.exp (inner ℝ w (z i)) ≤ ∑ j, Real.exp (inner ℝ w (z j)) :=
    Finset.single_le_sum (f := fun j => Real.exp (inner ℝ w (z j)))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog := Real.log_le_log (Real.exp_pos _) hle
  rw [Real.log_exp] at hlog
  linarith

/-- The loss is at least `exp (-‖w‖)`. -/
theorem exp_neg_norm_le_expLoss [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w : V) :
    Real.exp (-‖w‖) ≤ expLoss z w := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (-‖w‖) ≤ Real.exp (inner ℝ w (z i)) := by
    intro i _
    refine Real.exp_le_exp.mpr ?_
    have h1 := abs_real_inner_le_norm w (z i)
    have h2 : ‖w‖ * ‖z i‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 := neg_abs_le (inner ℝ w (z i))
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold expLoss
  calc Real.exp (-‖w‖) = (n : ℝ)⁻¹ * ((n : ℝ) * Real.exp (-‖w‖)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    _ ≤ (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ w (z i)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)

/-- **Smoothness of the loss (replaces Lemma C).** For `‖v‖ ≤ 1`,
`R (w + v) ≤ R w + ⟪G w, v⟫ + ¾ ‖v‖² R w`. -/
theorem expLoss_add_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w v : V) (hv : ‖v‖ ≤ 1) :
    expLoss z (w + v)
      ≤ expLoss z w + inner ℝ (gradExpLoss z w) v + 3 / 4 * ‖v‖ ^ 2 * expLoss z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Real.exp (inner ℝ (w + v) (z i))
        ≤ Real.exp (inner ℝ w (z i)) + inner ℝ (Real.exp (inner ℝ w (z i)) • z i) v
          + 3 / 4 * ‖v‖ ^ 2 * Real.exp (inner ℝ w (z i)) := by
    intro i _
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have hs : |inner ℝ v (z i)| ≤ 1 := le_trans h3 hv
    have hs2 : (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := by
      calc (inner ℝ v (z i)) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have he := exp_le_one_add_add_sq hs
    have hpos := (Real.exp_pos (inner ℝ w (z i))).le
    rw [inner_add_left, Real.exp_add, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [mul_le_mul_of_nonneg_left he hpos, mul_le_mul_of_nonneg_left hs2 hpos]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold expLoss gradExpLoss
  rw [real_inner_smul_left, sum_inner]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

end ImplicitBias
