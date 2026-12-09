/-
# M3c proofs, part 1: loss rates from `0` (M3c.0, M3c.1) and consistency (M3c.2)

M3c.0 and M3c.1 are the `1/t` rates already proved inside M3a and M3b
(`one_add_mul_expLoss_gdExp_le`, `one_add_mul_logisticLoss_gdLogistic_le`), restated with the
margin of an arbitrary max-margin direction and the rate constant written out.

M3c.2: gradient descent "from `w₀`" started at `0` is the gradient descent of M3a and M3b.
-/
import ImplicitBias.Spec.M3c
import ImplicitBias.M3a.Descent
import ImplicitBias.M3b.Descent

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem gdExpFrom_zero (z : Fin n → V) (η : ℝ) (w₀ : V) : gdExpFrom z η w₀ 0 = w₀ := rfl

theorem gdExpFrom_succ (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdExpFrom z η w₀ (t + 1)
      = gdExpFrom z η w₀ t - η • gradExpLoss z (gdExpFrom z η w₀ t) := rfl

theorem gdLogisticFrom_zero (z : Fin n → V) (η : ℝ) (w₀ : V) :
    gdLogisticFrom z η w₀ 0 = w₀ := rfl

theorem gdLogisticFrom_succ (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdLogisticFrom z η w₀ (t + 1)
      = gdLogisticFrom z η w₀ t - η • gradLogisticLoss z (gdLogisticFrom z η w₀ t) := rfl

/-- From `0`, `gdExpFrom` is `gdExp`. -/
theorem gdExpFrom_zero_start (z : Fin n → V) (η : ℝ) (t : ℕ) :
    gdExpFrom z η 0 t = gdExp z η t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gdExpFrom_succ, gdExp_succ, ih]

/-- From `0`, `gdLogisticFrom` is `gdLogistic`. -/
theorem gdLogisticFrom_zero_start (z : Fin n → V) (η : ℝ) (t : ℕ) :
    gdLogisticFrom z η 0 t = gdLogistic z η t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gdLogisticFrom_succ, gdLogistic_succ, ih]

/-- **M3c.2.** -/
theorem m3c_2 (z : Fin n → V) : M3c_2 z :=
  fun η t => ⟨gdExpFrom_zero_start z η t, gdLogisticFrom_zero_start z η t⟩

/-- **M3c.0.** The `1/t` rate for the exponential loss. -/
theorem m3c_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_0 z :=
  fun hz hsep η hη hη1 u₀ hu₀ t => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    exact one_add_mul_expLoss_gdExp_le z hz hu₀ hγ hη hη1 t

/-- **M3c.1.** The `1/t` rate for the logistic loss. -/
theorem m3c_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3c_1 z :=
  fun hz hsep η hη hη1 u₀ hu₀ t => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have h := one_add_mul_logisticLoss_gdLogistic_le z hz hu₀ hγ hη hη1 t
    unfold rateB at h
    exact h

end ImplicitBias
