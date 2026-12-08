/-
# M3a.0: the gradient of the exponential loss

`expLoss z w = (1/n) ∑ exp ⟪w, z i⟫` has gradient `gradExpLoss z w = (1/n) ∑ exp ⟪w, z i⟫ • z i`.

Each summand is `exp` composed with the continuous linear functional `v ↦ ⟪z i, v⟫`
(`InnerProductSpace.toDual ℝ V (z i)`), so its derivative is `exp ⟪z i, w⟫` times that
functional; sums and constant multiples of derivatives are derivatives. The last step
identifies the resulting functional with `toDual` of `gradExpLoss z w`.
-/
import ImplicitBias.Spec.M3a
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- `gradExpLoss` is the gradient of `expLoss`. -/
theorem hasGradientAt_expLoss (z : Fin n → V) (w : V) :
    HasGradientAt (expLoss z) (gradExpLoss z w) w := by
  -- derivative of each summand
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun v : V => Real.exp ((InnerProductSpace.toDual ℝ V (z i)) v))
        (Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w) • InnerProductSpace.toDual ℝ V (z i))
        w :=
    fun i _ => ((InnerProductSpace.toDual ℝ V (z i)).hasFDerivAt).exp
  have hfull := (HasFDerivAt.fun_sum hterm).const_mul ((n : ℝ)⁻¹)
  -- the loss, rewritten with the functionals `toDual (z i)`
  have hfun : expLoss z
      = fun y : V => (n : ℝ)⁻¹ * ∑ i, Real.exp ((InnerProductSpace.toDual ℝ V (z i)) y) := by
    funext y
    show (n : ℝ)⁻¹ * ∑ i, Real.exp (inner ℝ y (z i))
      = (n : ℝ)⁻¹ * ∑ i, Real.exp ((InnerProductSpace.toDual ℝ V (z i)) y)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  -- the functional attached to the claimed gradient
  have hder : InnerProductSpace.toDual ℝ V (gradExpLoss z w)
      = (n : ℝ)⁻¹ • ∑ i, Real.exp ((InnerProductSpace.toDual ℝ V (z i)) w)
          • InnerProductSpace.toDual ℝ V (z i) := by
    unfold gradExpLoss
    rw [map_smulₛₗ, map_sum, conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, conj_trivial, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt, hfun, hder]
  exact hfull

/-- **M3a.0 is proved.** -/
theorem m3a_0 (z : Fin n → V) : M3a_0 z :=
  fun w => hasGradientAt_expLoss z w

end ImplicitBias
