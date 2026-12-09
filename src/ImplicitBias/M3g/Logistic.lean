/-
# M3g proofs, part 3: the logistic loss is in the class (M3g.3)

Every condition is a fact about `logi` and `sigm` already proved for M3b
(`ImplicitBias/M3b/Loss.lean`).
-/
import ImplicitBias.Spec.M3g
import ImplicitBias.M3b.Loss
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ImplicitBias

/-- **M3g.3.** The logistic loss is in the class. -/
theorem m3g_3 : M3g_3 := by
  unfold M3g_3
  exact
    { a_pos := by norm_num
      c_nonneg := zero_le_one
      K_nonneg := zero_le_one
      hasDeriv := fun s =>
        ((Real.hasDerivAt_exp s).const_add 1).log (one_add_exp_pos s).ne'
      deriv_pos := fun s => sigm_pos s
      lower := fun s => by
        have h := half_exp_neg_le_logi (s := s) (a := -(min s 0))
          (neg_nonneg.mpr (min_le_right s 0)) (by rw [neg_neg]; exact min_le_left s 0)
        rw [neg_neg] at h
        show 1 / 2 * Real.exp (min s 0) ≤ logi s
        linarith
      tail := fun s => by
        show |logi s - sigm s| ≤ 1 * (logi s * sigm s)
        rw [abs_of_nonneg (sub_nonneg.mpr (sigm_le_logi s)), one_mul]
        exact logi_sub_sigm_le s
      smooth := fun s δ hδ => by
        show logi (s + δ) ≤ logi s + sigm s * δ + 1 * sigm s * δ ^ 2
        have h := logi_add_le s hδ
        nlinarith [mul_nonneg (sigm_pos s).le (sq_nonneg δ)] }

end ImplicitBias
