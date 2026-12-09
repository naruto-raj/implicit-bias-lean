/-
# M3g proofs, part 1: unfolding lemmas and consistency (M3g.5)

For `exp` and for `log (1 + exp)`, the general loss, gradient and iteration of
`Spec/M3g.lean` are those of M3a to M3c.
-/
import ImplicitBias.Spec.M3g
import ImplicitBias.M3c.Rates

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

theorem gdGenFrom_zero (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) :
    gdGenFrom φ' z η w₀ 0 = w₀ := rfl

theorem gdGenFrom_succ (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdGenFrom φ' z η w₀ (t + 1)
      = gdGenFrom φ' z η w₀ t - η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ t) := rfl

theorem genLoss_exp (z : Fin n → V) (w : V) : genLoss Real.exp z w = expLoss z w := rfl

theorem gradGenLoss_exp (z : Fin n → V) (w : V) :
    gradGenLoss Real.exp z w = gradExpLoss z w := rfl

theorem gdGenFrom_exp (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdGenFrom Real.exp z η w₀ t = gdExpFrom z η w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gdGenFrom_succ, gdExpFrom_succ, ih, gradGenLoss_exp]

theorem genLoss_logistic (z : Fin n → V) (w : V) :
    genLoss (fun s => Real.log (1 + Real.exp s)) z w = logisticLoss z w := rfl

theorem gradGenLoss_logistic (z : Fin n → V) (w : V) :
    gradGenLoss (fun s => Real.exp s / (1 + Real.exp s)) z w = gradLogisticLoss z w := rfl

theorem gdGenFrom_logistic (z : Fin n → V) (η : ℝ) (w₀ : V) (t : ℕ) :
    gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t = gdLogisticFrom z η w₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gdGenFrom_succ, gdLogisticFrom_succ, ih, gradGenLoss_logistic]

/-- **M3g.5.** -/
theorem m3g_5 (z : Fin n → V) : M3g_5 z := by
  unfold M3g_5
  exact ⟨fun w => genLoss_exp z w, fun η w₀ t => gdGenFrom_exp z η w₀ t,
    fun w => genLoss_logistic z w, fun η w₀ t => gdGenFrom_logistic z η w₀ t⟩

end ImplicitBias
