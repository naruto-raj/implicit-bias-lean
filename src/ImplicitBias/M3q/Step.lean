/-
# M3q proofs, part 6: one step of the potential (Step B of `docs/proof-M3q.md`)

With the shift `w̃` of `Shift.lean` (weight `A = a γ η c / n`), the remainder
`r = w - (log t / (a γ)) u₀ - wt - (2 log log t / a) v` changes by
`Δ = -η G(w) - (Δlog / (a γ)) u₀ - (2 Δlg / a) v` in one step, and

    -η ⟪r, G w⟫ - ⟪r, u₀⟫ / (a γ t) = (η/n) ∑ᵢ (φ' sᵢ - [αᵢ > 0] c t⁻¹ e^{a ⟪wt, zᵢ⟫}) yᵢ

with `yᵢ = -⟪r, zᵢ⟫` (`inner_identity`). `tail_upper` and `tail_lower` restate the tail of the
class in the variable `s`; `sample_term_le` bounds one summand for `s` deep in the tail.
-/
import ImplicitBias.M3q.Shift
import ImplicitBias.M3q.Terms
import ImplicitBias.M3q.Bounds
import ImplicitBias.M3q.Descent

set_option maxHeartbeats 200000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

theorem tail_upper (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s : ℝ} (hs : s < -up) :
    φ' s ≤ c * (1 + Real.exp (μp * s)) * Real.exp (a * s) := by
  obtain ⟨_, _, _, _, _, _, hU, _⟩ := h.tail
  have h1 := hU (-s) (by linarith)
  simp only [neg_neg, mul_neg] at h1
  exact h1

theorem tail_lower (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s : ℝ} (hs : s < -um) :
    c * (1 - Real.exp (μm * s)) * Real.exp (a * s) ≤ φ' s := by
  obtain ⟨_, _, _, _, _, _, _, hL⟩ := h.tail
  have h1 := hL (-s) (by linarith)
  simp only [neg_neg, mul_neg] at h1
  exact h1

/-- The depth from which the tail bounds apply. -/
noncomputable def tailDepth (μm up um : ℝ) : ℝ := up + um + Real.log 2 / μm + 1

/-- One summand, for `s = σ - y` deep in the tail. -/
theorem sample_term_le (h : IsSmoothTailLoss φ φ' β c a μp μm up um) {s σ y : ℝ} {p : ℝ}
    (hp : p = 0 ∨ p = 1) (hs : s = σ - y) (hdeep : s ≤ -tailDepth μm up um) :
    (φ' s - p * (c * Real.exp (a * σ))) * y
      ≤ (if p = 1 then c * Real.exp (a * σ)
            * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a
          else 2 * c * Real.exp (a * σ) / a) := by
  obtain ⟨hc, ha, hμp, hμm, hup, hum, _, _⟩ := h.tail
  have hl2 : 0 < Real.log 2 / μm := div_pos (Real.log_pos one_lt_two) hμm
  unfold tailDepth at hdeep
  have hsu : s < -up := by linarith
  have hsm : s < -um := by linarith
  have hs0 : s ≤ 0 := by linarith
  have hU := tail_upper h hsu
  have hL := tail_lower h hsm
  rcases hp with rfl | rfl
  · rw [ite_eq_right zero_ne_one, zero_mul, sub_zero]
    have hE : Real.exp (μp * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hf : φ' s ≤ (2 * c) * Real.exp (a * s) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_left hE 1) hc.le) (Real.exp_pos (a * s)).le
      linarith
    have := term_le_of_upper ha (by linarith : (0 : ℝ) ≤ 2 * c) (h.deriv_pos s).le hf
      (le_of_eq hs)
    linarith
  · rw [ite_eq_left rfl, one_mul]
    have hε : Real.exp (μm * s) ≤ 1 / 2 := by
      have h1 : μm * s ≤ -Real.log 2 := by
        have : μm * (Real.log 2 / μm) = Real.log 2 := by field_simp
        nlinarith
      calc Real.exp (μm * s) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr h1
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
    have := term_le_sv ha hc hμp hμm rfl hs hU hL hε
    have e : c * Real.exp (a * σ) * Real.exp (μp * σ) / a
        + c * Real.exp (a * σ) * Real.exp (2 * μm * (σ + 1 / a)) / a
        = c * Real.exp (a * σ) * (Real.exp (μp * σ) + Real.exp (2 * μm * (σ + 1 / a))) / a := by
      ring
    linarith

theorem posInd_cases (α : Fin n → ℝ) (i : Fin n) : posInd α i = 0 ∨ posInd α i = 1 := by
  unfold posInd; split_ifs <;> simp

/-- **The cancellation identity.** -/
theorem inner_identity (z : Fin n → V) (φ' : ℝ → ℝ) {α : Fin n → ℝ} {u₀ wt r w : V}
    {A a γ η c t : ℝ} (hrep : u₀ = -∑ i, α i • z i)
    (hshift : ∑ i, (posInd α i * (A * Real.exp (a * inner ℝ wt (z i)))) • z i
      = ∑ i, α i • z i)
    (hA : A = a * γ * η * c / n) (ha : a ≠ 0) (hγ : γ ≠ 0) (ht : t ≠ 0) :
    -(η * inner ℝ r (gradGenLoss φ' z w)) - 1 / (a * γ * t) * inner ℝ r u₀
      = η / n * ∑ i, (φ' (inner ℝ w (z i))
          - posInd α i * (c * t⁻¹ * Real.exp (a * inner ℝ wt (z i)))) * (-inner ℝ r (z i)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 := inner_gradGenLoss_right φ' z w r
  have h2 : inner ℝ r u₀
      = -∑ i, posInd α i * (A * Real.exp (a * inner ℝ wt (z i))) * inner ℝ r (z i) := by
    rw [hrep, inner_neg_right, ← hshift, inner_sum]
    simp only [real_inner_smul_right]
  rw [h1, h2]
  simp only [Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA]
  field_simp
  ring

end ImplicitBias
