/-
# M3g proofs, part 2: the exponential loss is in the class (M3g.2); sums (M3g.4)
-/
import ImplicitBias.Spec.M3g
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ImplicitBias

/-- A loss in the class is positive. -/
theorem IsTailLoss.pos {φ φ' : ℝ → ℝ} {a c K : ℝ} (h : IsTailLoss φ φ' a c K) (s : ℝ) :
    0 < φ s :=
  lt_of_lt_of_le (mul_pos h.a_pos (Real.exp_pos _)) (h.lower s)

/-- **M3g.2.** The exponential loss is in the class. -/
theorem m3g_2 : M3g_2 := by
  unfold M3g_2
  exact
    { a_pos := one_pos
      c_nonneg := le_refl 0
      K_nonneg := zero_le_one
      hasDeriv := fun s => Real.hasDerivAt_exp s
      deriv_pos := fun s => Real.exp_pos s
      lower := fun s => by
        rw [one_mul]
        exact Real.exp_le_exp.mpr (min_le_left s 0)
      tail := fun s => by simp
      smooth := fun s δ hδ => by
        have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hδ)).2
        have hs := Real.exp_pos s
        have hm := mul_le_mul_of_nonneg_left h hs.le
        rw [Real.exp_add]
        nlinarith [hm] }

/-- **M3g.4.** The class is closed under sums. -/
theorem m3g_4 : M3g_4 := by
  unfold M3g_4
  intro φ₁ φ₁' φ₂ φ₂' a₁ c₁ K₁ a₂ c₂ K₂ h₁ h₂
  exact
    { a_pos := add_pos h₁.a_pos h₂.a_pos
      c_nonneg := le_trans h₁.c_nonneg (le_max_left _ _)
      K_nonneg := le_trans h₁.K_nonneg (le_max_left _ _)
      hasDeriv := fun s => (h₁.hasDeriv s).fun_add (h₂.hasDeriv s)
      deriv_pos := fun s => add_pos (h₁.deriv_pos s) (h₂.deriv_pos s)
      lower := fun s => by
        have l₁ := h₁.lower s
        have l₂ := h₂.lower s
        show (a₁ + a₂) * Real.exp (min s 0) ≤ φ₁ s + φ₂ s
        nlinarith [l₁, l₂]
      tail := fun s => by
        show |φ₁ s + φ₂ s - (φ₁' s + φ₂' s)|
          ≤ max c₁ c₂ * ((φ₁ s + φ₂ s) * (φ₁' s + φ₂' s))
        have t₁ := h₁.tail s
        have t₂ := h₂.tail s
        have p₁ := h₁.pos s
        have p₂ := h₂.pos s
        have d₁ := h₁.deriv_pos s
        have d₂ := h₂.deriv_pos s
        have hM : 0 ≤ max c₁ c₂ := le_trans h₁.c_nonneg (le_max_left _ _)
        have m₁ : c₁ * (φ₁ s * φ₁' s) ≤ max c₁ c₂ * (φ₁ s * φ₁' s) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos p₁ d₁).le
        have m₂ : c₂ * (φ₂ s * φ₂' s) ≤ max c₁ c₂ * (φ₂ s * φ₂' s) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos p₂ d₂).le
        have cross : 0 ≤ max c₁ c₂ * (φ₁ s * φ₂' s + φ₂ s * φ₁' s) :=
          mul_nonneg hM (add_pos (mul_pos p₁ d₂) (mul_pos p₂ d₁)).le
        have e : φ₁ s + φ₂ s - (φ₁' s + φ₂' s) = (φ₁ s - φ₁' s) + (φ₂ s - φ₂' s) := by ring
        rw [e]
        have tri := abs_add_le (φ₁ s - φ₁' s) (φ₂ s - φ₂' s)
        nlinarith [tri, t₁, t₂, m₁, m₂, cross]
      smooth := fun s δ hδ => by
        show φ₁ (s + δ) + φ₂ (s + δ)
          ≤ φ₁ s + φ₂ s + (φ₁' s + φ₂' s) * δ + max K₁ K₂ * (φ₁' s + φ₂' s) * δ ^ 2
        have s₁ := h₁.smooth s δ hδ
        have s₂ := h₂.smooth s δ hδ
        have k₁ : K₁ * φ₁' s * δ ^ 2 ≤ max K₁ K₂ * φ₁' s * δ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (h₁.deriv_pos s).le) (sq_nonneg δ)
        have k₂ : K₂ * φ₂' s * δ ^ 2 ≤ max K₁ K₂ * φ₂' s * δ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (h₂.deriv_pos s).le) (sq_nonneg δ)
        nlinarith [s₁, s₂, k₁, k₂] }

end ImplicitBias
