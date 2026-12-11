/-
# M3n proofs, part 4: a loss in the class is at most a multiple of `exp` in the tail

Let `φ` be in the class `IsTailLoss`, and let `s₀` be a point with `c φ(s₀) ≤ 1/2`. Then
there is `B` with `φ' s ≤ B exp s` for all `s ≤ s₀` (`IsTailLoss.exists_deriv_le_mul_exp`).

No integral is used; two functions are shown to be nondecreasing on `(-∞, s₀]`:

* `φ` itself is nondecreasing, so `c φ ≤ 1/2`, `φ' ≤ 2 φ` and `2 φ ≤ 3 φ'` on `(-∞, s₀]`;
* `φ(s) exp(-s/2)`: its derivative is `(φ' - φ/2) exp(-s/2) ≥ 0`. Hence
  `φ(s) ≤ φ(s₀) exp(-s₀/2) exp(s/2)`;
* `φ(s) exp(-s + q exp(s/2))` with `q = 4 c φ(s₀) exp(-s₀/2)`: its derivative has the sign
  of `φ' - φ + (q/2) exp(s/2) φ`, and `φ - φ' ≤ c φ φ' ≤ 2 c φ · φ ≤ (q/2) exp(s/2) φ` by
  the previous point. Hence `φ(s) exp(-s) ≤ φ(s₀) exp(-s₀ + q exp(s₀/2))`.
-/
import ImplicitBias.M3g.Descent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace ImplicitBias

variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-- A loss in the class is nondecreasing. -/
theorem IsTailLoss.mono (h : IsTailLoss φ φ' a c K) : Monotone φ :=
  monotone_of_hasDerivAt_nonneg h.hasDeriv (fun s => (h.deriv_pos s).le)

/-- The condition `c φ ≤ 1/2` passes to smaller arguments. -/
theorem IsTailLoss.c_mul_le_of_le (h : IsTailLoss φ φ' a c K) {s₀ s : ℝ}
    (hs₀ : c * φ s₀ ≤ 1 / 2) (hs : s ≤ s₀) : c * φ s ≤ 1 / 2 :=
  le_trans (mul_le_mul_of_nonneg_left (h.mono hs) h.c_nonneg) hs₀

/-- `exp (-x/2) * exp (x/2) = 1`. -/
theorem exp_neg_half_mul_exp_half (x : ℝ) :
    Real.exp (-1 / 2 * x) * Real.exp (1 / 2 * x) = 1 := by
  have e : -1 / 2 * x + 1 / 2 * x = 0 := by ring
  rw [← Real.exp_add, e, Real.exp_zero]

/-- `exp (-x) * exp x = 1`. -/
theorem exp_neg_one_mul_exp (x : ℝ) : Real.exp (-1 * x) * Real.exp x = 1 := by
  have e : -1 * x + x = 0 := by ring
  rw [← Real.exp_add, e, Real.exp_zero]

/-- `φ(s) exp(-s/2)` is nondecreasing on `(-∞, s₀]`. -/
theorem IsTailLoss.mul_exp_neg_half_le (h : IsTailLoss φ φ' a c K) {s₀ : ℝ}
    (hs₀ : c * φ s₀ ≤ 1 / 2) {s : ℝ} (hs : s ≤ s₀) :
    φ s * Real.exp (-1 / 2 * s) ≤ φ s₀ * Real.exp (-1 / 2 * s₀) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => φ y * Real.exp (-1 / 2 * y))
      (φ' x * Real.exp (-1 / 2 * x) + φ x * (Real.exp (-1 / 2 * x) * (-1 / 2 * 1))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -1 / 2 * y) (-1 / 2 * 1) x :=
      (hasDerivAt_id' x).const_mul (-1 / 2)
    exact (h.hasDeriv x).mul h1.exp
  have hmono : MonotoneOn (fun y : ℝ => φ y * Real.exp (-1 / 2 * y)) (Set.Iic s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic s₀)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hd x).deriv]
    have hxs : x ≤ s₀ := interior_subset hx
    have h2 := h.two_mul_le_deriv (h.c_mul_le_of_le hs₀ hxs)
    have he := Real.exp_pos (-1 / 2 * x)
    have h3 : 0 ≤ φ' x - φ x / 2 := by linarith [h.deriv_pos x]
    nlinarith [mul_nonneg h3 he.le]
  have hres : φ s * Real.exp (-1 / 2 * s) ≤ φ s₀ * Real.exp (-1 / 2 * s₀) :=
    hmono (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr (le_refl s₀)) hs
  exact hres

/-- `φ(s) ≤ φ(s₀) exp(-s₀/2) exp(s/2)` for `s ≤ s₀`. -/
theorem IsTailLoss.le_mul_exp_half (h : IsTailLoss φ φ' a c K) {s₀ : ℝ}
    (hs₀ : c * φ s₀ ≤ 1 / 2) {s : ℝ} (hs : s ≤ s₀) :
    φ s ≤ φ s₀ * Real.exp (-1 / 2 * s₀) * Real.exp (1 / 2 * s) := by
  have h1 := mul_le_mul_of_nonneg_right (h.mul_exp_neg_half_le hs₀ hs)
    (Real.exp_pos (1 / 2 * s)).le
  have e1 : φ s * Real.exp (-1 / 2 * s) * Real.exp (1 / 2 * s) = φ s := by
    rw [mul_assoc, exp_neg_half_mul_exp_half, mul_one]
  rw [e1] at h1
  exact h1

/-- **The loss against `exp` in the tail.** If `c φ(s₀) ≤ 1/2`, there is `B` with
`φ s ≤ B exp s` for all `s ≤ s₀`. -/
theorem IsTailLoss.exists_le_mul_exp (h : IsTailLoss φ φ' a c K) {s₀ : ℝ}
    (hs₀ : c * φ s₀ ≤ 1 / 2) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, s ≤ s₀ → φ s ≤ B * Real.exp s := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 4 * c * (φ s₀ * Real.exp (-1 / 2 * s₀)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg)
      (mul_nonneg (h.pos s₀).le (Real.exp_pos _).le)
  have hd : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => φ y * Real.exp (-1 * y + q * Real.exp (1 / 2 * y)))
      (φ' x * Real.exp (-1 * x + q * Real.exp (1 / 2 * x))
        + φ x * (Real.exp (-1 * x + q * Real.exp (1 / 2 * x))
            * (-1 * 1 + q * (Real.exp (1 / 2 * x) * (1 / 2 * 1))))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 / 2 * y) (1 / 2 * 1) x :=
      (hasDerivAt_id' x).const_mul (1 / 2)
    have h2 : HasDerivAt (fun y : ℝ => q * Real.exp (1 / 2 * y))
        (q * (Real.exp (1 / 2 * x) * (1 / 2 * 1))) x := h1.exp.const_mul q
    have h3 : HasDerivAt (fun y : ℝ => -1 * y) (-1 * 1) x :=
      (hasDerivAt_id' x).const_mul (-1)
    have h4 : HasDerivAt (fun y : ℝ => -1 * y + q * Real.exp (1 / 2 * y))
        (-1 * 1 + q * (Real.exp (1 / 2 * x) * (1 / 2 * 1))) x := h3.add h2
    exact (h.hasDeriv x).mul h4.exp
  have hmono : MonotoneOn
      (fun y : ℝ => φ y * Real.exp (-1 * y + q * Real.exp (1 / 2 * y))) (Set.Iic s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic s₀)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hd x).deriv]
    have hxs : x ≤ s₀ := interior_subset hx
    have hcx := h.c_mul_le_of_le hs₀ hxs
    have htail := (abs_le.mp (h.tail x)).2
    have h2 := h.deriv_le_two_mul hcx
    have hφ := h.le_mul_exp_half hs₀ hxs
    have hpos := h.pos x
    have hE := Real.exp_pos (-1 * x + q * Real.exp (1 / 2 * x))
    have t1 : c * (φ x * φ' x) ≤ c * (φ x * (2 * φ x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hpos.le) h.c_nonneg
    have t2 : c * φ x * φ x
        ≤ c * φ x * (φ s₀ * Real.exp (-1 / 2 * s₀) * Real.exp (1 / 2 * x)) :=
      mul_le_mul_of_nonneg_left hφ (mul_nonneg h.c_nonneg hpos.le)
    have t3 : q * (Real.exp (1 / 2 * x) * φ x)
        = 4 * c * (φ s₀ * Real.exp (-1 / 2 * s₀)) * (Real.exp (1 / 2 * x) * φ x) := by
      rw [hq]
    have key : 0 ≤ φ' x - φ x + q / 2 * (Real.exp (1 / 2 * x) * φ x) := by
      nlinarith [htail, t1, t2, t3]
    nlinarith [mul_nonneg key hE.le]
  refine ⟨φ s₀ * Real.exp (-1 * s₀ + q * Real.exp (1 / 2 * s₀)),
    mul_nonneg (h.pos s₀).le (Real.exp_pos _).le, fun s hs => ?_⟩
  have hres : φ s * Real.exp (-1 * s + q * Real.exp (1 / 2 * s))
      ≤ φ s₀ * Real.exp (-1 * s₀ + q * Real.exp (1 / 2 * s₀)) :=
    hmono (Set.mem_Iic.mpr hs) (Set.mem_Iic.mpr (le_refl s₀)) hs
  have hexp : Real.exp (-1 * s) ≤ Real.exp (-1 * s + q * Real.exp (1 / 2 * s)) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hq0 (Real.exp_pos (1 / 2 * s)).le])
  have h1 := mul_le_mul_of_nonneg_left hexp (h.pos s).le
  have h2 := mul_le_mul_of_nonneg_right (le_trans h1 hres) (Real.exp_pos s).le
  have e1 : φ s * Real.exp (-1 * s) * Real.exp s = φ s := by
    rw [mul_assoc, exp_neg_one_mul_exp, mul_one]
  rw [e1] at h2
  exact h2

/-- **The derivative against `exp` in the tail.** If `c φ(s₀) ≤ 1/2`, there is `B` with
`φ' s ≤ B exp s` for all `s ≤ s₀`. -/
theorem IsTailLoss.exists_deriv_le_mul_exp (h : IsTailLoss φ φ' a c K) {s₀ : ℝ}
    (hs₀ : c * φ s₀ ≤ 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, s ≤ s₀ → φ' s ≤ B * Real.exp s := by
  obtain ⟨B, hB, hle⟩ := h.exists_le_mul_exp hs₀
  refine ⟨2 * B, by linarith, fun s hs => ?_⟩
  have h1 := h.deriv_le_two_mul (h.c_mul_le_of_le hs₀ hs)
  have h2 := hle s hs
  nlinarith [h1, h2]

end ImplicitBias
