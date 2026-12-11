/-
# M3q: a loss in the class that M3n and M3p do not cover (non-vacuity witness)

    φ s = log (1 + e^s) + (2/3) log (1 + e^{3s/2}),     φ' s = σ s + σ (3s/2),

with `σ s = e^s / (1 + e^s)`. In the paper's variable `u = -s`,
`e^{-u} (1 - e^{-u/2}) ≤ φ' (-u) ≤ e^{-u} (1 + e^{-u/2})` for `u > 1`, so the tail exponents
are `μ₊ = μ₋ = 1/2 < 1`.

* `isSmoothTailLoss_phi`: `φ` is in the class with `β = 5/8`, `c = a = 1`, `μ± = 1/2`,
  `u± = 1`;
* `not_isTailLoss_phi`: `φ` is not an `IsTailLoss` for any constants. The relative error
  `(φ' - φ) / (φ φ')` grows like `e^{-s/2}` as `s → -∞`, so M3n and M3p say nothing about it;
* `m3q_hypotheses_satisfiable`: with the data of `ImplicitBias/M3a/NonVacuity.lean`, `L = 1`
  and `η = 1`, every hypothesis of M3q.2 holds.
-/
import ImplicitBias.Spec.M3q
import ImplicitBias.M3q.Logistic
import ImplicitBias.M3a.NonVacuity

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias.NonVacuityM3q

open ImplicitBias ImplicitBias.NonVacuityM3a

/-- The loss. -/
noncomputable def phi (s : ℝ) : ℝ := logi s + 2 / 3 * logi (3 / 2 * s)

/-- Its derivative. -/
noncomputable def phi' (s : ℝ) : ℝ := sigm s + sigm (3 / 2 * s)

theorem hasDerivAt_logi (s : ℝ) : HasDerivAt logi (sigm s) s :=
  ((Real.hasDerivAt_exp s).const_add 1).log (one_add_exp_pos s).ne'

theorem hasDerivAt_phi (s : ℝ) : HasDerivAt phi (phi' s) s := by
  have h2 := (hasDerivAt_logi (3 / 2 * s)).comp s ((hasDerivAt_id s).const_mul (3 / 2))
  have h3 := (hasDerivAt_logi s).add (h2.const_mul (2 / 3))
  convert h3 using 1
  · rfl
  · unfold phi'; ring

theorem sigm_le_exp (s : ℝ) : sigm s ≤ Real.exp s := by
  unfold sigm
  rw [div_le_iff₀ (one_add_exp_pos s)]
  nlinarith [Real.exp_pos s]

theorem exp_sub_sq_le_sigm (s : ℝ) : Real.exp s - Real.exp s ^ 2 ≤ sigm s := by
  unfold sigm
  rw [le_div_iff₀ (one_add_exp_pos s)]
  nlinarith [pow_pos (Real.exp_pos s) 3]

theorem smooth_phi (s δ : ℝ) :
    phi (s + δ) ≤ phi s + phi' s * δ + 5 / 8 / 2 * δ ^ 2 := by
  have h1 := m3h_2 s δ
  have h2 := m3h_2 (3 / 2 * s) (3 / 2 * δ)
  have e : 3 / 2 * (s + δ) = 3 / 2 * s + 3 / 2 * δ := by ring
  unfold phi phi'
  show Real.log (1 + Real.exp (s + δ)) + 2 / 3 * Real.log (1 + Real.exp (3 / 2 * (s + δ)))
    ≤ Real.log (1 + Real.exp s) + 2 / 3 * Real.log (1 + Real.exp (3 / 2 * s))
      + (Real.exp s / (1 + Real.exp s) + Real.exp (3 / 2 * s) / (1 + Real.exp (3 / 2 * s))) * δ
      + 5 / 8 / 2 * δ ^ 2
  rw [e]
  nlinarith [h1, h2]

theorem tail_phi : HasTightExpTail (fun u => phi' (-u)) 1 1 (1 / 2) (1 / 2) 1 1 := by
  refine ⟨one_pos, one_pos, by norm_num, by norm_num, one_pos, one_pos, fun u _ => ?_,
    fun u hu => ?_⟩
  · have h1 := sigm_le_exp (-u)
    have h2 := sigm_le_exp (3 / 2 * -u)
    have e : Real.exp (3 / 2 * -u) = Real.exp (-(1 / 2 * u)) * Real.exp (-(1 * u)) := by
      rw [← Real.exp_add]; ring_nf
    show sigm (-u) + sigm (3 / 2 * -u)
      ≤ 1 * (1 + Real.exp (-(1 / 2 * u))) * Real.exp (-(1 * u))
    rw [e] at h2
    have e2 : Real.exp (-(1 * u)) = Real.exp (-u) := by ring_nf
    rw [e2] at h2 ⊢
    nlinarith
  · have h1 := exp_sub_sq_le_sigm (-u)
    have h2 := sigm_pos (3 / 2 * -u)
    have h3 : Real.exp (-u) ≤ Real.exp (-(1 / 2 * u)) := Real.exp_le_exp.mpr (by linarith)
    have hE := Real.exp_pos (-u)
    show 1 * (1 - Real.exp (-(1 / 2 * u))) * Real.exp (-(1 * u))
      ≤ sigm (-u) + sigm (3 / 2 * -u)
    have e2 : Real.exp (-(1 * u)) = Real.exp (-u) := by ring_nf
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left h3 hE.le]

theorem tendsto_phi_atBot : Tendsto phi atBot (𝓝 0) := by
  have h1 := tendsto_logi_atBot
  have h2 : Tendsto (fun s : ℝ => logi (3 / 2 * s)) atBot (𝓝 0) :=
    tendsto_logi_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 3 / 2))
  have h3 := h1.add (h2.const_mul (2 / 3))
  simp only [mul_zero, add_zero] at h3
  exact h3

/-- **`φ` is in the class of M3q.** -/
theorem isSmoothTailLoss_phi :
    IsSmoothTailLoss phi phi' (5 / 8) 1 1 (1 / 2) (1 / 2) 1 1 :=
  { hasDeriv := hasDerivAt_phi
    pos := fun s => by
      unfold phi; have := logi_pos s; have := logi_pos (3 / 2 * s); positivity
    deriv_pos := fun s => by
      unfold phi'; have := sigm_pos s; have := sigm_pos (3 / 2 * s); positivity
    tendsto_zero := tendsto_phi_atBot
    smooth := smooth_phi
    deriv_lower := fun S => ⟨sigm S, sigm_pos S, fun s hs => by
      show sigm S ≤ sigm s + sigm (3 / 2 * s)
      have h1 : sigm S ≤ sigm s := sigm_mono hs
      have h2 := sigm_pos (3 / 2 * s)
      linarith⟩
    tail := tail_phi }

/-- **`φ` is not an `IsTailLoss`.** -/
theorem not_isTailLoss_phi (a c K : ℝ) : ¬ IsTailLoss phi phi' a c K := by
  intro h
  have hc := h.c_nonneg
  set r : ℝ := 1 / (48 * (c + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 48 := by
    rw [hr]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  set s := 2 * Real.log r with hs
  have ex : Real.exp s = r ^ 2 := by
    rw [hs, show (2 : ℝ) * Real.log r = ((2 : ℕ) : ℝ) * Real.log r by norm_num,
      Real.exp_nat_mul, Real.exp_log hr0]
  have ey : Real.exp (3 / 2 * s) = r ^ 3 := by
    rw [hs, show (3 / 2 : ℝ) * (2 * Real.log r) = ((3 : ℕ) : ℝ) * Real.log r by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hr0]
  have t := h.tail s
  have a1 := exp_sub_sq_le_sigm s
  have a2 := exp_sub_sq_le_sigm (3 / 2 * s)
  have b1 := logi_le_exp s
  have b2 := logi_le_exp (3 / 2 * s)
  have c1 := sigm_le_exp s
  have c2 := sigm_le_exp (3 / 2 * s)
  have p1 := logi_pos s
  have p2 := logi_pos (3 / 2 * s)
  have q1 := sigm_pos s
  have q2 := sigm_pos (3 / 2 * s)
  rw [ex] at a1 b1 c1
  rw [ey] at a2 b2 c2
  unfold phi phi' at t
  -- `φ' - φ ≥ r³/3 - r⁴ - r⁶` and `φ φ' ≤ 4 r⁴`
  have hlow : r ^ 3 / 3 - r ^ 4 - r ^ 6
      ≤ sigm s + sigm (3 / 2 * s) - (logi s + 2 / 3 * logi (3 / 2 * s)) := by
    have e1 : (r ^ 2) ^ 2 = r ^ 4 := by ring
    have e2 : (r ^ 3) ^ 2 = r ^ 6 := by ring
    rw [e1] at a1
    rw [e2] at a2
    linarith
  have hrle : r ≤ 1 := by linarith
  have hr3 : r ^ 3 ≤ r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hrle (sq_nonneg r)
    have e : r ^ 3 = r ^ 2 * r := by ring
    linarith
  have hphi : logi s + 2 / 3 * logi (3 / 2 * s) ≤ 2 * r ^ 2 := by linarith
  have hphi' : sigm s + sigm (3 / 2 * s) ≤ 2 * r ^ 2 := by linarith
  have hprod : (logi s + 2 / 3 * logi (3 / 2 * s)) * (sigm s + sigm (3 / 2 * s)) ≤ 4 * r ^ 4 := by
    have := mul_le_mul hphi hphi' (by positivity) (by positivity)
    have e : 2 * r ^ 2 * (2 * r ^ 2) = 4 * r ^ 4 := by ring
    linarith
  have habs := le_abs_self (sigm s + sigm (3 / 2 * s) - (logi s + 2 / 3 * logi (3 / 2 * s)))
  rw [abs_sub_comm] at habs
  have h4 : r ^ 3 / 3 - r ^ 4 - r ^ 6 ≤ c * (4 * r ^ 4) := by
    have := mul_le_mul_of_nonneg_left hprod hc
    linarith
  -- divide by `r³`: `1/3 - r - r³ ≤ 4 c r`, impossible for `r = 1/(48 (c+1))`
  have h5 : 1 / 3 - r - r ^ 3 ≤ 4 * c * r := by
    have hr3p : 0 < r ^ 3 := pow_pos hr0 3
    have e : r ^ 3 / 3 - r ^ 4 - r ^ 6 = r ^ 3 * (1 / 3 - r - r ^ 3) := by ring
    have e2 : c * (4 * r ^ 4) = r ^ 3 * (4 * c * r) := by ring
    rw [e, e2] at h4
    exact le_of_mul_le_mul_left h4 hr3p
  have h6 : 4 * c * r < 1 / 12 := by
    rw [hr]
    rw [show 4 * c * (1 / (48 * (c + 1))) = c / (12 * (c + 1)) by field_simp; ring]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have h7 : r ^ 3 ≤ r := by
    have hr2 : r ^ 2 ≤ 1 := by
      have := mul_le_mul hrle hrle hr0.le zero_le_one
      nlinarith
    have := mul_le_mul_of_nonneg_left hr2 hr0.le
    have e : r ^ 3 = r * r ^ 2 := by ring
    linarith
  linarith

/-- **Non-vacuity of M3q.2.** -/
theorem m3q_hypotheses_satisfiable :
    IsSmoothTailLoss phi phi' (5 / 8) 1 1 (1 / 2) (1 / 2) 1 1
      ∧ (∀ a c K : ℝ, ¬ IsTailLoss phi phi' a c K)
      ∧ Separable z
      ∧ (∀ v : EuclideanSpace ℝ (Fin 2), ((2 : ℕ) : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ 1 * ‖v‖ ^ 2)
      ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) * (5 / 8) * 1 < 2 := by
  refine ⟨isSmoothTailLoss_phi, not_isTailLoss_phi, separable_z, fun v => ?_, one_pos,
    by norm_num⟩
  have hb : ∀ i, (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := fun i => by
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 := mul_le_mul_of_nonneg_left (norm_z_le i) (norm_nonneg v)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs] at this
  rw [Fin.sum_univ_two]
  have := hb 0
  have := hb 1
  push_cast
  linarith

end ImplicitBias.NonVacuityM3q
