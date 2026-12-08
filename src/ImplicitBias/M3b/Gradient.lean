/-
# M3b.0: the gradient of the logistic loss

`logisticLoss z w = (1/n) ∑ log (1 + exp ⟪w, z i⟫)` has gradient
`gradLogisticLoss z w = (1/n) ∑ (exp ⟪w, z i⟫ / (1 + exp ⟪w, z i⟫)) • z i`.

As for M3a.0, each summand is a composition with the continuous linear functional
`v ↦ ⟪z i, v⟫` (`InnerProductSpace.toDual ℝ V (z i)`): first `exp`, then adding `1`, then
`log`, which is differentiable there because `1 + exp s ≠ 0`. Sums and constant multiples of
derivatives are derivatives. The last step identifies the resulting functional with `toDual`
of `gradLogisticLoss z w`.
-/
import ImplicitBias.Spec.M3b
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ}

/-- `gradLogisticLoss` is the gradient of `logisticLoss`. -/
theorem hasGradientAt_logisticLoss (z : Fin n → V) (w : V) :
    HasGradientAt (logisticLoss z) (gradLogisticLoss z w) w := by
  -- `1 + exp s` is never zero
  have hne : ∀ s : ℝ, 1 + Real.exp s ≠ 0 := fun s => by
    have := Real.exp_pos s
    linarith
  -- derivative of each summand
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun v : V => Real.log (1 + Real.exp ((InnerProductSpace.toDual ℝ V (z i)) v)))
        ((1 + Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w))⁻¹
          • (Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w)
            • InnerProductSpace.toDual ℝ V (z i)))
        w :=
    fun i _ => ((((InnerProductSpace.toDual ℝ V (z i)).hasFDerivAt).exp).const_add 1).log
      (hne _)
  have hfull := (HasFDerivAt.fun_sum hterm).const_mul ((n : ℝ)⁻¹)
  -- the loss, rewritten with the functionals `toDual (z i)`
  have hfun : logisticLoss z
      = fun y : V => (n : ℝ)⁻¹
          * ∑ i, Real.log (1 + Real.exp ((InnerProductSpace.toDual ℝ V (z i)) y)) := by
    funext y
    show (n : ℝ)⁻¹ * ∑ i, Real.log (1 + Real.exp (inner ℝ y (z i)))
      = (n : ℝ)⁻¹ * ∑ i, Real.log (1 + Real.exp ((InnerProductSpace.toDual ℝ V (z i)) y))
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  -- the functional attached to the claimed gradient
  have hder : InnerProductSpace.toDual ℝ V (gradLogisticLoss z w)
      = (n : ℝ)⁻¹ • ∑ i, (1 + Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w))⁻¹
          • (Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w)
            • InnerProductSpace.toDual ℝ V (z i)) := by
    unfold gradLogisticLoss
    rw [map_smulₛₗ, map_sum, conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, conj_trivial, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      smul_smul, div_eq_inv_mul]
  rw [hasGradientAt_iff_hasFDerivAt, hfun, hder]
  exact hfull

/-- **M3b.0 is proved.** -/
theorem m3b_0 (z : Fin n → V) : M3b_0 z :=
  fun w => hasGradientAt_logisticLoss z w

end ImplicitBias
