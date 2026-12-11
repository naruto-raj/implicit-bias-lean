/-
# M3q proofs, part 1: the logistic loss is in the class `IsSmoothTailLoss` (M3q.0)

Every field is a fact already proved: the derivative as in M3g.3, positivity (M3b), the
quadratic bound (M3h.2), the tight exponential tail (M3n.0). New here: the limit at `-∞`
and the lower bound of the derivative on half-lines (the sigmoid is increasing).
-/
import ImplicitBias.Spec.M3q
import ImplicitBias.M3b.Loss
import ImplicitBias.M3h.Smooth
import ImplicitBias.M3n.Tail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias

/-- The sigmoid is increasing. -/
theorem sigm_mono {S s : ℝ} (hs : S ≤ s) :
    Real.exp S / (1 + Real.exp S) ≤ Real.exp s / (1 + Real.exp s) := by
  rw [div_le_div_iff₀ (one_add_exp_pos S) (one_add_exp_pos s)]
  have h := Real.exp_le_exp.mpr hs
  nlinarith [h]

/-- `log (1 + exp s) → 0` as `s → -∞`. -/
theorem tendsto_logi_atBot :
    Tendsto (fun s : ℝ => Real.log (1 + Real.exp s)) atBot (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 1 + Real.exp s) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  rw [add_zero] at h1
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto).comp h1
  rw [Real.log_one] at h2
  exact h2

/-- **M3q.0.** The logistic loss is in the class, with `β = 1/4` and all tail constants `1`. -/
theorem m3q_0 : M3q_0 := by
  unfold M3q_0
  exact
    { hasDeriv := fun s =>
        ((Real.hasDerivAt_exp s).const_add 1).log (one_add_exp_pos s).ne'
      pos := fun s => logi_pos s
      deriv_pos := fun s => sigm_pos s
      tendsto_zero := tendsto_logi_atBot
      smooth := fun s δ => m3h_2 s δ
      deriv_lower := fun S => ⟨Real.exp S / (1 + Real.exp S), sigm_pos S, fun s hs => sigm_mono hs⟩
      tail := by
        have h := m3n_0
        unfold M3n_0 at h
        exact h.2 }

end ImplicitBias
