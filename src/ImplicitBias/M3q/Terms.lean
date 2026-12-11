/-
# M3q proofs, part 4: the per-sample inequalities of Step B (`docs/proof-M3q.md`)

Real-variable lemmas. In Step B a sample contributes `(φ' s - K) y` to the change of
`‖r t‖²`, where `y` is a coordinate of the remainder, `s = ⟪w t, z i⟫` is written through the
decomposition as `σ - y` (or bounded by it), and `K = c e^{aσ}` is the matching term of the
shift (`K = 0` for samples without positive weight).

* `term_le_of_upper`: samples without positive weight, `φ' s ≤ c' e^{a s}` and `s ≤ σ - y`;
* `term_le_sv`: samples with positive weight, from the two tail bounds.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ImplicitBias

/-- `y e^{-a y} ≤ 1 / a`. -/
theorem mul_exp_neg_le {a y : ℝ} (ha : 0 < a) : y * Real.exp (-(a * y)) ≤ 1 / a := by
  have h1 := Real.add_one_le_exp (a * y)
  have h2 : Real.exp (a * y) * Real.exp (-(a * y)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 := Real.exp_pos (-(a * y))
  rw [le_div_iff₀ ha]
  nlinarith

/-- A sample without positive weight: `f y ≤ c e^{aσ} / a`. -/
theorem term_le_of_upper {f a c s σ y : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hf0 : 0 ≤ f)
    (hf : f ≤ c * Real.exp (a * s)) (hs : s ≤ σ - y) :
    f * y ≤ c * Real.exp (a * σ) / a := by
  have hR : 0 ≤ c * Real.exp (a * σ) / a := by positivity
  rcases le_or_gt y 0 with hy | hy
  · nlinarith
  · have e1 : Real.exp (a * s) ≤ Real.exp (a * σ) * Real.exp (-(a * y)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 : f ≤ c * Real.exp (a * σ) * Real.exp (-(a * y)) := by
      have := mul_le_mul_of_nonneg_left e1 hc
      linarith [this, hf, show c * (Real.exp (a * σ) * Real.exp (-(a * y)))
        = c * Real.exp (a * σ) * Real.exp (-(a * y)) by ring]
    have h2 := mul_exp_neg_le (y := y) ha
    have hce : 0 ≤ c * Real.exp (a * σ) := by positivity
    calc f * y ≤ c * Real.exp (a * σ) * Real.exp (-(a * y)) * y :=
          mul_le_mul_of_nonneg_right h1 hy.le
      _ = c * Real.exp (a * σ) * (y * Real.exp (-(a * y))) := by ring
      _ ≤ c * Real.exp (a * σ) * (1 / a) := mul_le_mul_of_nonneg_left h2 hce
      _ = c * Real.exp (a * σ) / a := by ring

/-- A sample with positive weight: `(f - K) y ≤ K e^{μ₊σ}/a + K e^{2μ₋(σ + 1/a)}/a`. -/
theorem term_le_sv {f a c μp μm s σ y K : ℝ} (ha : 0 < a) (hc : 0 < c) (hμp : 0 < μp)
    (hμm : 0 < μm) (hK : K = c * Real.exp (a * σ)) (hs : s = σ - y)
    (hup : f ≤ c * (1 + Real.exp (μp * s)) * Real.exp (a * s))
    (hlo : c * (1 - Real.exp (μm * s)) * Real.exp (a * s) ≤ f)
    (hε : Real.exp (μm * s) ≤ 1 / 2) :
    (f - K) * y ≤ K * Real.exp (μp * σ) / a + K * Real.exp (2 * μm * (σ + 1 / a)) / a := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have hA : 0 ≤ K * Real.exp (μp * σ) / a := by positivity
  have hB : 0 ≤ K * Real.exp (2 * μm * (σ + 1 / a)) / a := by positivity
  have hes : c * Real.exp (a * s) = K * Real.exp (-(a * y)) := by
    rw [hK, hs, mul_assoc, ← Real.exp_add]
    ring_nf
  rcases le_or_gt 0 y with hy | hy
  · -- `y ≥ 0`: the upper tail bound
    have hE : Real.exp (μp * s) ≤ Real.exp (μp * σ) :=
      Real.exp_le_exp.mpr (by rw [hs]; nlinarith)
    have hey : Real.exp (-(a * y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hey0 := Real.exp_pos (-(a * y))
    have h1 : f ≤ K * Real.exp (-(a * y)) * (1 + Real.exp (μp * σ)) := by
      have e : c * (1 + Real.exp (μp * s)) * Real.exp (a * s)
          = K * Real.exp (-(a * y)) * (1 + Real.exp (μp * s)) := by
        rw [← hes]; ring
      rw [e] at hup
      have := mul_le_mul_of_nonneg_left (add_le_add_left hE 1)
        (mul_pos hK0 hey0).le
      linarith
    have h2 : f - K ≤ K * Real.exp (μp * σ) * Real.exp (-(a * y)) := by
      have := mul_le_mul_of_nonneg_left hey hK0.le
      nlinarith
    have h3 := mul_exp_neg_le (y := y) ha
    have hKE : 0 ≤ K * Real.exp (μp * σ) := by positivity
    have h4 : (f - K) * y ≤ K * Real.exp (μp * σ) * (y * Real.exp (-(a * y))) := by
      have := mul_le_mul_of_nonneg_right h2 hy
      linarith [this, show K * Real.exp (μp * σ) * Real.exp (-(a * y)) * y
        = K * Real.exp (μp * σ) * (y * Real.exp (-(a * y))) by ring]
    have h5 := mul_le_mul_of_nonneg_left h3 hKE
    have e : K * Real.exp (μp * σ) * (1 / a) = K * Real.exp (μp * σ) / a := by ring
    linarith
  · -- `y < 0`: the lower tail bound, `p = -y`
    set p := -y with hp
    have hp0 : 0 < p := by linarith
    set ε := Real.exp (μm * s) with hεdef
    have hε0 : 0 < ε := Real.exp_pos _
    have hlin : 1 + a * p ≤ Real.exp (a * p) := by
      have := Real.add_one_le_exp (a * p); linarith
    have e2 : Real.exp (-(a * y)) = Real.exp (a * p) := by rw [hp]; congr 1; ring
    have h1 : K * (1 + a * p) * (1 - ε) ≤ f := by
      have hl : c * (1 - ε) * Real.exp (a * s) = K * Real.exp (a * p) * (1 - ε) := by
        rw [← e2, ← hes]; ring
      rw [hl] at hlo
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hK0.le)
        (by linarith : (0 : ℝ) ≤ 1 - ε)
      linarith
    have h2 : (f - K) * y ≤ K * p * (ε - a * p / 2) := by
      have : (f - K) * y = (K - f) * p := by rw [hp]; ring
      rw [this]
      have h3 : K - f ≤ K * (ε - a * p / 2) := by
        have h7 := mul_nonneg (mul_nonneg hK0.le (mul_pos ha hp0).le)
          (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)
        have e : K * (1 + a * p) * (1 - ε) = K - K * ε + K * (a * p) - K * (a * p) * ε := by ring
        have e' : K * (a * p) * (1 / 2 - ε) = K * (a * p) / 2 - K * (a * p) * ε := by ring
        rw [e] at h1
        rw [e'] at h7
        nlinarith
      nlinarith
    rcases le_or_gt ε (a * p / 2) with hc1 | hc1
    · have : K * p * (ε - a * p / 2) ≤ 0 := by
        have := mul_pos hK0 hp0
        nlinarith
      linarith
    · -- then `a p < 2 ε ≤ 1`, so `s < σ + 1/a` and `ε ≤ e^{μ₋(σ + 1/a)}`
      have hap : a * p < 1 := by linarith
      have hsl : s ≤ σ + 1 / a := by
        have : p ≤ 1 / a := by rw [le_div_iff₀ ha]; linarith
        rw [hs]; linarith
      have hεb : ε ≤ Real.exp (μm * (σ + 1 / a)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsl hμm.le)
      have hq : K * p * (ε - a * p / 2) ≤ K * ε ^ 2 / (2 * a) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (a * p - ε), hK0]
      have hsq : ε ^ 2 ≤ Real.exp (2 * μm * (σ + 1 / a)) := by
        have e : Real.exp (2 * μm * (σ + 1 / a)) = Real.exp (μm * (σ + 1 / a)) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [e]
        exact pow_le_pow_left₀ hε0.le hεb 2
      have h4 : K * ε ^ 2 / (2 * a) ≤ K * Real.exp (2 * μm * (σ + 1 / a)) / a := by
        rw [div_le_div_iff₀ (by positivity) ha]
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hK0.le) ha.le
        have h6 : 0 ≤ K * Real.exp (2 * μm * (σ + 1 / a)) * a := by positivity
        nlinarith
      linarith

end ImplicitBias
