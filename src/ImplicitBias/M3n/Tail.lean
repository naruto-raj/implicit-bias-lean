/-
# M3n proofs, part 1: `exp` and the logistic loss have a tight exponential tail (M3n.0)

With `x = exp (-u) > 0`:
* exponential loss: `x ≤ (1 + x) x` and `(1 - x) x ≤ x`;
* logistic loss: `x / (1 + x) ≤ (1 + x) x` and `(1 - x) x ≤ x / (1 + x)`, the second because
  `(1 - x) (1 + x) ≤ 1`.

The condition `u > 1` of the definition is not needed for these two losses.
-/
import ImplicitBias.Spec.M3n
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ImplicitBias

/-- **M3n.0 is proved.** -/
theorem m3n_0 : M3n_0 := by
  unfold M3n_0 HasTightExpTail
  refine ⟨⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, fun u _ => ?_, fun u _ => ?_⟩,
    ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, fun u _ => ?_, fun u _ => ?_⟩⟩
  · have hx := Real.exp_pos (-u)
    simp only [one_mul]
    nlinarith [mul_pos hx hx]
  · have hx := Real.exp_pos (-u)
    simp only [one_mul]
    nlinarith [mul_pos hx hx]
  · have hx := Real.exp_pos (-u)
    have h1 : 0 < 1 + Real.exp (-u) := by linarith
    simp only [one_mul]
    rw [div_le_iff₀ h1]
    nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]
  · have hx := Real.exp_pos (-u)
    have h1 : 0 < 1 + Real.exp (-u) := by linarith
    simp only [one_mul]
    rw [le_div_iff₀ h1]
    nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]

end ImplicitBias
