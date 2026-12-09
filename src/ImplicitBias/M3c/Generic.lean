/-
# M3c proofs, part 2: two arguments that do not depend on the loss or the starting point

* `tendsto_zero_of_sub_sq`: a positive sequence with `R (t+1) ≤ R t - c (R t)²`, `c > 0`,
  tends to zero (indeed `c t R t ≤ 1`).
* `tendsto_direction_of_margin`: if a sequence `w t` satisfies
  `γ ‖w t‖ - C ≤ margin z (w t)` and `exp (-‖w t‖) ≤ R t → 0`, then `w t ≠ 0` from some step
  on and `w t / ‖w t‖` tends to the max-margin direction. This is the last step of M3a.3,
  for an arbitrary sequence.
* `potential_div'`: dividing a potential bound by `γ²`.
-/
import ImplicitBias.M3a.Direction

open Filter Topology

namespace ImplicitBias

/-- A positive real sequence with `R (t+1) ≤ R t - c (R t)²` and `c > 0` tends to zero. -/
theorem tendsto_zero_of_sub_sq {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hpos : ∀ t, 0 < R t)
    (hstep : ∀ t, R (t + 1) ≤ R t - c * R t ^ 2) : Tendsto R atTop (𝓝 0) := by
  have hcR : ∀ t, c * R t ≤ 1 := by
    intro t
    by_contra h
    have h' : 1 < c * R t := not_le.mp h
    have h1 := mul_pos (hpos t) (sub_pos.mpr h')
    have h2 := hstep t
    have h3 := hpos (t + 1)
    nlinarith [h1, h2, h3]
  have hrate : ∀ t : ℕ, c * (t : ℝ) * R t ≤ 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      have h := rate_step (mul_nonneg hc.le ht) hc.le (hcR t) ih (hstep t)
      have hcast : c * ((t + 1 : ℕ) : ℝ) = c * (t : ℝ) + c := by
        push_cast
        ring
      rw [hcast]
      exact h
  have hlim : Tendsto (fun t : ℕ => c⁻¹ * (1 / ((t : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c⁻¹
    rwa [mul_zero] at h
  have hbound : ∀ t : ℕ, R (t + 1) ≤ c⁻¹ * (1 / ((t : ℝ) + 1)) := by
    intro t
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hpos' : 0 < c * ((t : ℝ) + 1) := mul_pos hc ht
    have hle : c * ((t : ℝ) + 1) * R (t + 1) ≤ 1 := by
      have h := hrate (t + 1)
      push_cast at h
      exact h
    have hfac : 0 ≤ c⁻¹ * (1 / ((t : ℝ) + 1)) :=
      mul_nonneg (inv_nonneg.mpr hc.le) (div_nonneg zero_le_one ht.le)
    calc R (t + 1)
        = c⁻¹ * (1 / ((t : ℝ) + 1)) * (c * ((t : ℝ) + 1) * R (t + 1)) := by
          rw [one_div, ← mul_inv, inv_mul_cancel_left₀ hpos'.ne']
      _ ≤ c⁻¹ * (1 / ((t : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hle hfac
      _ = c⁻¹ * (1 / ((t : ℝ) + 1)) := mul_one _
  have hshift : Tendsto (fun t => R (t + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun t => (hpos (t + 1)).le) hbound hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Dividing a potential bound by `γ²`. Here `lR` stands for `log R`, `x` for a nonnegative
term that is dropped, and `P` for the starting value of the potential. -/
theorem potential_div' {γ a lR D P x : ℝ} (hγ2 : 0 < γ ^ 2) (hD : P ≤ D * γ ^ 2)
    (hpot : γ ^ 2 * lR + γ ^ 3 * a + x ≤ P) (hx : 0 ≤ x) : γ * a - D + lR ≤ 0 := by
  have key : γ ^ 2 * (γ * a - D + lR) ≤ γ ^ 2 * 0 := by nlinarith
  exact le_of_mul_le_mul_left key hγ2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- **From a margin bound to the direction.** If `γ ‖w t‖ - C ≤ margin z (w t)` for all `t`
and `exp (-‖w t‖) ≤ R t` with `R t → 0`, then `w t` is nonzero from some step on and its
direction tends to the max-margin direction `u₀`. -/
theorem tendsto_direction_of_margin [NeZero n] (z : Fin n → V) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀) (w : ℕ → V) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ t, margin z u₀ * ‖w t‖ - C ≤ margin z (w t)) {R : ℕ → ℝ}
    (hlow : ∀ t, Real.exp (-‖w t‖) ≤ R t) (hR : Tendsto R atTop (𝓝 0)) :
    (∃ T : ℕ, ∀ t, T ≤ t → w t ≠ 0) ∧
      Tendsto (fun t => (‖w t‖)⁻¹ • w t) atTop (𝓝 u₀) := by
  have hR' := Metric.tendsto_atTop.mp hR
  have key : ∀ B : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → B < ‖w t‖ := by
    intro B
    obtain ⟨N, hN⟩ := hR' (Real.exp (-B)) (Real.exp_pos _)
    refine ⟨N, fun t ht => ?_⟩
    have h1 := hN t ht
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : Real.exp (-‖w t‖) < Real.exp (-B) :=
      lt_of_le_of_lt (hlow t) (lt_of_le_of_lt (le_abs_self _) h1)
    have h := Real.exp_lt_exp.mp h2
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := key 0
    refine ⟨N, fun t ht h0 => ?_⟩
    have h := hN t ht
    rw [h0, norm_zero] at h
    exact lt_irrefl _ h
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hden : 0 < margin z u₀ * ε ^ 2 := mul_pos hγ (pow_pos hε 2)
    obtain ⟨N, hN⟩ := key (4 * C / (margin z u₀ * ε ^ 2))
    refine ⟨N, fun t ht => ?_⟩
    have h3 : 4 * C / (margin z u₀ * ε ^ 2) < ‖w t‖ := hN t ht
    have h40 : (0 : ℝ) ≤ 4 * C := by linarith
    have hwpos : 0 < ‖w t‖ := lt_of_le_of_lt (div_nonneg h40 hden.le) h3
    have hw : ‖w t‖ ≠ 0 := hwpos.ne'
    have h4 : 4 * C < ‖w t‖ * (margin z u₀ * ε ^ 2) := (div_lt_iff₀ hden).mp h3
    have hinv : ‖w t‖⁻¹ * ‖w t‖ = 1 := inv_mul_cancel₀ hw
    have hinv0 : 0 ≤ ‖w t‖⁻¹ := inv_nonneg.mpr hwpos.le
    have hunit : ‖‖w t‖⁻¹ • w t‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, hinv]
    have hmul := mul_le_mul_of_nonneg_left (hm t) hinv0
    have hhom := mul_margin_le_margin_smul z (w t) hinv0
    have hγinv : margin z u₀ * (‖w t‖⁻¹ * ‖w t‖) = margin z u₀ := by
      rw [hinv, mul_one]
    have hA0 : margin z u₀ - C * ‖w t‖⁻¹ ≤ margin z (‖w t‖⁻¹ • w t) := by linarith
    have hA := mul_norm_sub_sq_le z hu₀ hunit (mul_nonneg hC hinv0) hA0
    have hA1 := mul_le_mul_of_nonneg_right hA hwpos.le
    rw [four_mul_mul_inv_mul hw] at hA1
    have hlt : margin z u₀ * ‖w t‖ * ‖‖w t‖⁻¹ • w t - u₀‖ ^ 2
        < margin z u₀ * ‖w t‖ * ε ^ 2 := by linarith
    have hsq : ‖‖w t‖⁻¹ • w t - u₀‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left hlt (mul_nonneg hγ.le hwpos.le)
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end ImplicitBias
