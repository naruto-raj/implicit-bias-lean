/-
# M3e proofs, part 1: a quadratic upper bound for the logistic loss, valid for every step

Write `ℓ = logi` and `σ = sigm` for the per-sample loss and its derivative.

* `k x = x/4 - σ x` has derivative `1/4 - eˣ/(1 + eˣ)² ≥ 0`, so it is nondecreasing;
* hence the gap `H y = ℓ x + σ x (y - x) + (y - x)²/8 - ℓ y`, whose derivative is
  `k y - k x`, is nondecreasing on `[x, ∞)` and nonincreasing on `(-∞, x]`; as `H x = 0`,
  `ℓ y ≤ ℓ x + σ x (y - x) + (y - x)²/8` for all real `x`, `y`;
* averaging over the samples: `R (w + v) ≤ R w + ⟪G w, v⟫ + ‖v‖²/8` when `‖z i‖ ≤ 1`;
* one step of gradient descent: `R (w - η G w) ≤ R w - η (1 - η/8) ‖G w‖²`.

Unlike the bound of `ImplicitBias/M3b/Loss.lean` (`logisticLoss_add_le`), there is no
condition on the size of `v`.
-/
import ImplicitBias.M3b.Loss
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ImplicitBias

/-! ### Facts about real numbers -/

/-- The derivative of `x ↦ x/4 - σ x`. -/
theorem hasDerivAt_quarter_sub_sigm (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / 4 - sigm y)
      (1 / 4 - (Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x)
        / (1 + Real.exp x) ^ 2) x := by
  have h1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ => 1 + Real.exp y) (Real.exp x) x := h1.const_add 1
  have h3 : HasDerivAt (fun y : ℝ => Real.exp y / (1 + Real.exp y))
      ((Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2) x :=
    h1.fun_div h2 (one_add_exp_pos x).ne'
  have h4 : HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x := (hasDerivAt_id' x).div_const 4
  exact h4.sub h3

/-- `x ↦ x/4 - σ x` is nondecreasing: the derivative of `σ` is at most `1/4`. -/
theorem monotone_quarter_sub_sigm : Monotone (fun y : ℝ => y / 4 - sigm y) := by
  refine monotone_of_deriv_nonneg (fun x => (hasDerivAt_quarter_sub_sigm x).differentiableAt)
    (fun x => ?_)
  rw [(hasDerivAt_quarter_sub_sigm x).deriv]
  have hpos := one_add_exp_pos x
  have hd : (Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2
      ≤ 1 / 4 := by
    rw [div_le_iff₀ (pow_pos hpos 2)]
    nlinarith [sq_nonneg (1 - Real.exp x)]
  linarith

theorem quarter_sub_sigm_le {a b : ℝ} (h : a ≤ b) : a / 4 - sigm a ≤ b / 4 - sigm b :=
  monotone_quarter_sub_sigm h

/-- The gap in the quadratic upper bound at base point `x`. -/
noncomputable def logiGap (x t : ℝ) : ℝ :=
  logi x + sigm x * (t - x) + (t - x) * (t - x) / 8 - logi t

theorem hasDerivAt_logiGap (x t : ℝ) :
    HasDerivAt (logiGap x) (sigm x + (t - x) / 4 - sigm t) t := by
  have hid : HasDerivAt (fun s : ℝ => s - x) 1 t := (hasDerivAt_id' t).sub_const x
  have hlin : HasDerivAt (fun s : ℝ => sigm x * (s - x)) (sigm x * 1) t :=
    hid.const_mul (sigm x)
  have hquad : HasDerivAt (fun s : ℝ => (s - x) * (s - x) / 8)
      ((1 * (t - x) + (t - x) * 1) / 8) t := (hid.mul hid).div_const 8
  have hlog : HasDerivAt (fun s : ℝ => logi s) (sigm t) t :=
    ((Real.hasDerivAt_exp t).const_add 1).log (one_add_exp_pos t).ne'
  have h : HasDerivAt
      (fun s : ℝ => logi x + sigm x * (s - x) + (s - x) * (s - x) / 8 - logi s)
      (sigm x * 1 + (1 * (t - x) + (t - x) * 1) / 8 - sigm t) t :=
    ((hlin.const_add (logi x)).add hquad).sub hlog
  have h' : HasDerivAt
      (fun s : ℝ => logi x + sigm x * (s - x) + (s - x) * (s - x) / 8 - logi s)
      (sigm x + (t - x) / 4 - sigm t) t := h.congr_deriv (by ring)
  exact h'

theorem logiGap_self (x : ℝ) : logiGap x x = 0 := by
  unfold logiGap
  ring

/-- **The quadratic upper bound.** `ℓ y ≤ ℓ x + σ x (y - x) + (y - x)²/8` for all `x`, `y`. -/
theorem logi_le_add_sq (x y : ℝ) :
    logi y ≤ logi x + sigm x * (y - x) + (y - x) * (y - x) / 8 := by
  have hdiff : Differentiable ℝ (logiGap x) := fun t => (hasDerivAt_logiGap x t).differentiableAt
  have hkey : 0 ≤ logiGap x y := by
    rcases le_total x y with hxy | hyx
    · have hmono : MonotoneOn (logiGap x) (Set.Ici x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici x) hdiff.continuous.continuousOn
          hdiff.differentiableOn (fun t ht => ?_)
        rw [interior_Ici] at ht
        have hxt : x < t := ht
        rw [(hasDerivAt_logiGap x t).deriv]
        have hk := quarter_sub_sigm_le hxt.le
        linarith
      have h := hmono (Set.mem_Ici.mpr (le_refl x)) (Set.mem_Ici.mpr hxy) hxy
      rwa [logiGap_self] at h
    · have hanti : AntitoneOn (logiGap x) (Set.Iic x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic x) hdiff.continuous.continuousOn
          hdiff.differentiableOn (fun t ht => ?_)
        rw [interior_Iic] at ht
        have htx : t < x := ht
        rw [(hasDerivAt_logiGap x t).deriv]
        have hk := quarter_sub_sigm_le htx.le
        linarith
      have h := hanti (Set.mem_Iic.mpr hyx) (Set.mem_Iic.mpr (le_refl x)) hyx
      rwa [logiGap_self] at h
  unfold logiGap at hkey
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-! ### The loss -/

/-- **Smoothness, for steps of any size.** `R (w + v) ≤ R w + ⟪G w, v⟫ + ‖v‖²/8`. -/
theorem logisticLoss_add_le_sq [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (w v : V) :
    logisticLoss z (w + v)
      ≤ logisticLoss z w + inner ℝ (gradLogisticLoss z w) v + ‖v‖ ^ 2 / 8 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      logi (inner ℝ (w + v) (z i))
        ≤ logi (inner ℝ w (z i)) + inner ℝ (sigm (inner ℝ w (z i)) • z i) v
          + ‖v‖ ^ 2 / 8 := by
    intro i _
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have hs2 : (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := by
      calc (inner ℝ v (z i)) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h4 := logi_le_add_sq (inner ℝ w (z i)) (inner ℝ w (z i) + inner ℝ v (z i))
    rw [add_sub_cancel_left] at h4
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [h4, hs2]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (n : ℝ)⁻¹ * ((n : ℝ) * (‖v‖ ^ 2 / 8)) = ‖v‖ ^ 2 / 8 := by
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have h := mul_le_mul_of_nonneg_left hsum hn
  rw [mul_add, mul_add, e] at h
  rw [logisticLoss_eq, logisticLoss_eq, gradLogisticLoss_eq, real_inner_smul_left, sum_inner]
  exact h

/-- **One step of gradient descent, for any step size.**
`R (w - η G w) ≤ R w - η (1 - η/8) ‖G w‖²`. -/
theorem logisticLoss_step_le_wide [NeZero n] (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ}
    (hη : 0 < η) (w : V) :
    logisticLoss z (w - η • gradLogisticLoss z w)
      ≤ logisticLoss z w - η * (1 - η / 8) * ‖gradLogisticLoss z w‖ ^ 2 := by
  have e2 : ‖-(η • gradLogisticLoss z w)‖ = η * ‖gradLogisticLoss z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have e1 : inner ℝ (gradLogisticLoss z w) (-(η • gradLogisticLoss z w))
      = -(η * ‖gradLogisticLoss z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := logisticLoss_add_le_sq z hz w (-(η • gradLogisticLoss z w))
  rw [← sub_eq_add_neg w (η • gradLogisticLoss z w), e1, e2] at h
  nlinarith [h]

end ImplicitBias
