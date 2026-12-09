/-
# M3h, supporting lemma: the class is closed under shifts to the right

If `φ` is in the class with constants `a`, `c`, `K` and `τ ≥ 0`, then `s ↦ φ (s - τ)` is in
the class with constants `a · exp (-τ)`, `c`, `K`. The tail and smoothness conditions do not
change under a shift; only the constant of the lower bound does. Global smoothness is
unchanged as well. This is not a statement of `Spec/M3h.lean`; it is used to build the
non-vacuity example of M3h.
-/
import ImplicitBias.Spec.M3g
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace ImplicitBias

variable {φ φ' : ℝ → ℝ} {a c K β : ℝ}

/-- The class is closed under shifts to the right. -/
theorem IsTailLoss.shift (h : IsTailLoss φ φ' a c K) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsTailLoss (fun s => φ (s - τ)) (fun s => φ' (s - τ)) (a * Real.exp (-τ)) c K :=
  { a_pos := mul_pos h.a_pos (Real.exp_pos _)
    c_nonneg := h.c_nonneg
    K_nonneg := h.K_nonneg
    hasDeriv := fun s => HasDerivAt.comp_sub_const s τ (h.hasDeriv (s - τ))
    deriv_pos := fun s => h.deriv_pos (s - τ)
    lower := fun s => by
      show a * Real.exp (-τ) * Real.exp (min s 0) ≤ φ (s - τ)
      have hl := h.lower (s - τ)
      have hmin : -τ + min s 0 ≤ min (s - τ) 0 :=
        le_min (by linarith [min_le_left s 0]) (by linarith [min_le_right s 0])
      have he := Real.exp_le_exp.mpr hmin
      rw [Real.exp_add] at he
      have hm := mul_le_mul_of_nonneg_left he h.a_pos.le
      linarith
    tail := fun s => h.tail (s - τ)
    smooth := fun s δ hδ => by
      have hs := h.smooth (s - τ) δ hδ
      have e : s + δ - τ = s - τ + δ := by ring
      show φ (s + δ - τ) ≤ φ (s - τ) + φ' (s - τ) * δ + K * φ' (s - τ) * δ ^ 2
      rw [e]
      exact hs }

/-- Global smoothness is unchanged by a shift. -/
theorem smooth_shift (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2) (τ : ℝ) :
    ∀ s δ : ℝ, φ (s + δ - τ) ≤ φ (s - τ) + φ' (s - τ) * δ + β / 2 * δ ^ 2 := by
  intro s δ
  have hs := hsm (s - τ) δ
  have e : s + δ - τ = s - τ + δ := by ring
  rw [e]
  exact hs

end ImplicitBias
