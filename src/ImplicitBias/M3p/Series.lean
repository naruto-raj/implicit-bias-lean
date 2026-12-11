/-
# M3p proofs, part 1: elementary real analysis (Step 5 of `docs/proof-M3p.md`)

* `sq_step_bound`: the discrete comparison lemma;
* `sum_inv_mul_log_sq_le'`: partial sums of `1 / (t (log t)²)` are bounded;
* `loglog_succ_sub_le`: `0 ≤ log (log (s + 1)) - log (log s) ≤ 1 / s` for `s ≥ 3`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 100000

namespace ImplicitBias

/-- If `x (t+1)² ≤ x t² + a t + b t * x t` from step `T` on, then
`x (T + k) ≤ 1 + x T + ∑_{j<k} (a (T+j) + b (T+j))`. -/
theorem sq_step_bound (x a b : ℕ → ℝ) (T : ℕ) (hx : ∀ t, 0 ≤ x t) (ha : ∀ t, 0 ≤ a t)
    (hb : ∀ t, 0 ≤ b t)
    (h : ∀ k, x (T + (k + 1)) ^ 2 ≤ x (T + k) ^ 2 + a (T + k) + b (T + k) * x (T + k))
    (k : ℕ) :
    x (T + k) ≤ 1 + x T + ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero, add_zero]
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨y, hy⟩ : ∃ y, y = 1 + x T + ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) :=
      ⟨_, rfl⟩
    rw [← hy] at ih
    have hs : 0 ≤ ∑ j ∈ Finset.range k, (a (T + j) + b (T + j)) :=
      Finset.sum_nonneg fun j _ => add_nonneg (ha _) (hb _)
    have hy1 : 1 ≤ y := by
      rw [hy]
      linarith [hx T]
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have hgoal : x (T + (k + 1)) ≤ y + (a (T + k) + b (T + k)) := by
      by_contra hlt
      push_neg at hlt
      have h1 := h k
      have h2 := mul_nonneg (sub_nonneg.mpr ih) (add_nonneg (hx (T + k)) hy0)
      have h3 := mul_le_mul_of_nonneg_left ih (hb (T + k))
      have h4 := mul_nonneg (ha (T + k)) (sub_nonneg.mpr hy1)
      have h5 := mul_pos (sub_pos.mpr hlt)
        (show 0 < x (T + (k + 1)) + (y + (a (T + k) + b (T + k))) by
          linarith [hx (T + (k + 1)), ha (T + k), hb (T + k)])
      have h6 := mul_nonneg (add_nonneg (ha (T + k)) (hb (T + k))) hy0
      nlinarith [h1, h2, h3, h4, h5, h6, sq_nonneg (a (T + k) + b (T + k))]
    rw [hy] at hgoal
    linarith

theorem one_lt_log_of_three_le {s : ℝ} (h : 3 ≤ s) : 1 < Real.log s := by
  have h1 := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three h)
  rwa [Real.log_exp] at h1

/-- `log y - log x ≤ (y - x) / x` for positive `x`, `y`. -/
theorem log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log y - Real.log x ≤ (y - x) / x := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have e : y / x - 1 = (y - x) / x := by
    rw [sub_div, div_self hx.ne']
  rw [e] at h1
  exact h1

theorem inv_mul_log_sq_le {s : ℝ} (hs : 3 ≤ s) :
    1 / (s * Real.log s ^ 2) ≤ 1 / Real.log (s - 1) - 1 / Real.log s := by
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hA : 0 < Real.log (s - 1) := Real.log_pos (by linarith)
  have hAB : Real.log (s - 1) ≤ Real.log s := Real.log_le_log hs1 (by linarith)
  have hB : 0 < Real.log s := lt_of_lt_of_le hA hAB
  have hd := log_sub_log_le hs0 hs1
  have e : (s - 1 - s) / s = -(1 / s) := by ring
  rw [e] at hd
  have e2 : 1 / Real.log (s - 1) - 1 / Real.log s
      = (Real.log s - Real.log (s - 1)) / (Real.log (s - 1) * Real.log s) := by
    rw [div_sub_div _ _ hA.ne' hB.ne', one_mul, mul_one]
  have e3 : 1 / (s * Real.log s ^ 2) = 1 / s / Real.log s ^ 2 := by
    rw [div_div]
  rw [e2, e3]
  have hBB := mul_le_mul_of_nonneg_right hAB hB.le
  exact div_le_div₀ (by linarith) (by linarith) (mul_pos hA hB) (by nlinarith [hBB])

theorem sum_inv_mul_log_sq_le (T : ℕ) (hT : 3 ≤ T) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2)
      ≤ 1 / Real.log ((T : ℝ) - 1) - 1 / Real.log (((T + k : ℕ) : ℝ) - 1) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero, add_zero, sub_self, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h3 : (3 : ℝ) ≤ ((T + k : ℕ) : ℝ) := by
      exact_mod_cast le_trans hT (Nat.le_add_right T k)
    have h := inv_mul_log_sq_le h3
    have e : (((T + (k + 1) : ℕ) : ℝ) - 1) = ((T + k : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e]
    linarith

/-- Partial sums of `1 / (t (log t)²)` from `T ≥ 3` are at most `1 / log (T - 1)`. -/
theorem sum_inv_mul_log_sq_le' (T : ℕ) (hT : 3 ≤ T) (k : ℕ) :
    ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2)
      ≤ 1 / Real.log ((T : ℝ) - 1) := by
  have h := sum_inv_mul_log_sq_le T hT k
  have h3 : (3 : ℝ) ≤ ((T + k : ℕ) : ℝ) := by
    exact_mod_cast le_trans hT (Nat.le_add_right T k)
  have hp : 0 ≤ 1 / Real.log (((T + k : ℕ) : ℝ) - 1) :=
    div_nonneg zero_le_one (Real.log_nonneg (by linarith))
  linarith

/-- `0 ≤ log (log (s + 1)) - log (log s) ≤ 1 / s` for `s ≥ 3`. -/
theorem loglog_succ_sub_le {s : ℝ} (hs : 3 ≤ s) :
    0 ≤ Real.log (Real.log (s + 1)) - Real.log (Real.log s) ∧
      Real.log (Real.log (s + 1)) - Real.log (Real.log s) ≤ 1 / s := by
  have hs0 : 0 < s := by linarith
  have h1 := one_lt_log_of_three_le hs
  have hL : Real.log s ≤ Real.log (s + 1) := Real.log_le_log hs0 (by linarith)
  have hL0 : 0 < Real.log s := by linarith
  constructor
  · have h2 := Real.log_le_log hL0 hL
    linarith
  · have h2 := log_sub_log_le hL0 (lt_of_lt_of_le hL0 hL)
    have h3 := log_sub_log_le hs0 (show 0 < s + 1 by linarith)
    have e : (s + 1 - s) / s = 1 / s := by ring
    rw [e] at h3
    have hp : 0 ≤ 1 / s := div_nonneg zero_le_one hs0.le
    have h4 : (Real.log (s + 1) - Real.log s) / Real.log s ≤ 1 / s := by
      rw [div_le_iff₀ hL0]
      have h5 := mul_le_mul_of_nonneg_left h1.le hp
      linarith
    linarith

end ImplicitBias
