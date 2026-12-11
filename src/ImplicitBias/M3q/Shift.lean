/-
# M3q proofs, part 3: the shift `w̃` (Step A of `docs/proof-M3q.md`)

For weights `α ≥ 0`, `A > 0` and `a > 0` there is `w̃` with

    ∑ᵢ [α i > 0] · A exp (a ⟪w̃, z i⟫) • z i = ∑ᵢ α i • z i.

Proof: on `W = posSpan z α` the function
`F x = ∑ᵢ ([α i > 0] (A/a) exp (a ⟪x, z i⟫) - α i ⟪x, z i⟫)` is continuous and coercive
(`F x ≥ wabs z α x - C ≥ κ ‖x‖ - C`), so it has a minimiser `x₀` on `W`. Its gradient
`g = ∑ᵢ ([α i > 0] A exp (a ⟪x₀, z i⟫) - α i) • z i` lies in `W`, and the derivative of
`τ ↦ F (x₀ + τ g)` at `0` is `‖g‖²`, which vanishes at a minimum. No linear independence of
the samples is needed.
-/
import ImplicitBias.M3p.Main

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The indicator of a positive weight. -/
noncomputable def posInd (α : Fin n → ℝ) (i : Fin n) : ℝ := if 0 < α i then 1 else 0

theorem posInd_nonneg (α : Fin n → ℝ) (i : Fin n) : 0 ≤ posInd α i := by
  unfold posInd; split_ifs <;> norm_num

/-- `(A/a) e^{a y} ≥ 2 b y - (2 b / a) |1 - log (2 b / A)|` (tangent line of `exp`). -/
theorem exp_ge_linear {A a b y : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) :
    2 * b * y - 2 * b / a * |1 - Real.log (2 * b / A)| ≤ A / a * Real.exp (a * y) := by
  have hM : 0 < 2 * b / A := by positivity
  have h1 := Real.add_one_le_exp (a * y - Real.log (2 * b / A))
  rw [Real.exp_sub, Real.exp_log hM, le_div_iff₀ hM] at h1
  have h2 : (a * y - Real.log (2 * b / A) + 1) * (2 * b / A) * (A / a)
      = 2 * b * y + 2 * b / a * (1 - Real.log (2 * b / A)) := by
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt (div_pos hA ha))
  rw [h2] at h3
  have h4 : -(2 * b / a * |1 - Real.log (2 * b / A)|) ≤ 2 * b / a * (1 - Real.log (2 * b / A)) := by
    have := neg_abs_le (1 - Real.log (2 * b / A))
    have hp : 0 ≤ 2 * b / a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  have e : Real.exp (a * y) * (A / a) = A / a * Real.exp (a * y) := by ring
  linarith [h3, h4, e]

/-- Per-sample lower bound: `[α > 0] (A/a) e^{a y} - α y ≥ α |y| - C`. -/
theorem term_ge {A a α y : ℝ} (hA : 0 < A) (ha : 0 < a) (hα : 0 ≤ α) :
    α * |y| - (if 0 < α then 2 * α / a * |1 - Real.log (2 * α / A)| else 0)
      ≤ (if 0 < α then (1 : ℝ) else 0) * (A / a * Real.exp (a * y)) - α * y := by
  by_cases h : 0 < α
  · simp only [h, if_true, one_mul]
    have hE : 0 ≤ A / a * Real.exp (a * y) := by positivity
    have hl := exp_ge_linear (y := y) hA ha h
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith
    · rw [abs_of_nonpos hy]
      have : 0 ≤ 2 * α / a * |1 - Real.log (2 * α / A)| := by positivity
      linarith
  · have h0 : α = 0 := le_antisymm (not_lt.mp h) hα
    simp [h0]

/-- **Step A.** -/
theorem exists_shift [FiniteDimensional ℝ V] (z : Fin n → V) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∃ w : V, ∑ i, (posInd α i * (A * Real.exp (a * inner ℝ w (z i)))) • z i
      = ∑ i, α i • z i := by
  classical
  set W := posSpan z α with hW
  let F : V → ℝ := fun x => ∑ i, (posInd α i * (A / a * Real.exp (a * inner ℝ x (z i)))
    - α i * inner ℝ x (z i))
  let C : ℝ := ∑ i, (if 0 < α i then 2 * α i / a * |1 - Real.log (2 * α i / A)| else 0)
  have hFlow : ∀ x : V, wabs z α x - C ≤ F x := by
    intro x
    have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      term_ge (y := inner ℝ x (z i)) hA ha (hα i)
    rw [Finset.sum_sub_distrib] at h
    unfold wabs
    exact h
  have hFc : Continuous F := by
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.sub (continuous_const.mul (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.inner continuous_const))))) (continuous_const.mul
        (continuous_id.inner continuous_const))
  obtain ⟨κ, hκ, hκv⟩ := kappa_posSpan z hα
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|F 0| + C) / κ + 1 := ⟨_, rfl⟩
  have hKc : IsCompact ((W : Set V) ∩ Metric.closedBall (0 : V) R) :=
    (isCompact_closedBall (0 : V) R).inter_left W.isClosed_of_finiteDimensional
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hne : ((W : Set V) ∩ Metric.closedBall (0 : V) R).Nonempty :=
    ⟨0, W.zero_mem, Metric.mem_closedBall_self hR0⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hne hFc.continuousOn
  have hglob : ∀ x ∈ W, F x₀ ≤ F x := by
    intro x hx
    by_cases hxR : ‖x‖ ≤ R
    · exact isMinOn_iff.mp hmin x ⟨hx, mem_closedBall_zero_iff.mpr hxR⟩
    · have h1 := hκv x hx
      have h2 := hFlow x
      have h3 := isMinOn_iff.mp hmin 0 ⟨W.zero_mem, Metric.mem_closedBall_self hR0⟩
      have h4 : κ * R < κ * ‖x‖ := mul_lt_mul_of_pos_left (not_le.mp hxR) hκ
      have h5 : κ * R = |F 0| + C + κ := by rw [hR]; field_simp
      have h6 := le_abs_self (F 0)
      linarith
  -- the gradient at the minimiser
  let c : Fin n → ℝ := fun i => posInd α i * (A * Real.exp (a * inner ℝ x₀ (z i))) - α i
  let g : V := ∑ i, c i • z i
  have hgW : g ∈ W := by
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : 0 < α i
    · exact Submodule.smul_mem _ _ (mem_posSpan z α hi)
    · have h0 : α i = 0 := le_antisymm (not_lt.mp hi) (hα i)
      have : c i = 0 := by simp [c, posInd, h0]
      rw [this, zero_smul]
      exact W.zero_mem
  have hderiv : HasDerivAt (fun τ : ℝ => F (x₀ + τ • g)) (∑ i, c i * inner ℝ g (z i)) 0 := by
    have hfun : (fun τ : ℝ => F (x₀ + τ • g)) = fun τ => ∑ i,
        (posInd α i * (A / a * Real.exp (a * (inner ℝ x₀ (z i) + τ * inner ℝ g (z i))))
          - α i * (inner ℝ x₀ (z i) + τ * inner ℝ g (z i))) := by
      funext τ
      simp only [F, inner_add_left, real_inner_smul_left]
    rw [hfun]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hlin : HasDerivAt (fun τ : ℝ => inner ℝ x₀ (z i) + τ * inner ℝ g (z i))
        (inner ℝ g (z i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ g (z i))).const_add
        (inner ℝ x₀ (z i))
    have hexp := ((Real.hasDerivAt_exp _).comp 0 (hlin.const_mul a))
    have h1 := (hexp.const_mul (A / a)).const_mul (posInd α i)
    have h2 := hlin.const_mul (α i)
    have := h1.sub h2
    convert this using 1
    · rfl
    · have ha0 : a ≠ 0 := ha.ne'
      simp only [c, zero_mul, add_zero]
      field_simp
  have hlocmin : IsLocalMin (fun τ : ℝ => F (x₀ + τ • g)) 0 := by
    refine Filter.Eventually.of_forall fun τ => ?_
    simp only [zero_smul, add_zero]
    exact hglob _ (W.add_mem hx₀.1 (W.smul_mem τ hgW))
  have hz := hlocmin.hasDerivAt_eq_zero hderiv
  have hgg : inner ℝ g g = ∑ i, c i * inner ℝ g (z i) := by
    simp only [g]
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  rw [← hgg, real_inner_self_eq_norm_sq] at hz
  have hg0 : g = 0 := by
    have : ‖g‖ = 0 := by nlinarith [norm_nonneg g]
    exact norm_eq_zero.mp this
  refine ⟨x₀, ?_⟩
  have : ∑ i, c i • z i = 0 := hg0
  simp only [c, sub_smul, Finset.sum_sub_distrib] at this
  exact sub_eq_zero.mp this

end ImplicitBias
