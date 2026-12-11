/-
# M3m proofs, part 3: the part orthogonal to the support vectors is bounded (M3m.2)

Paper plan: `docs/proof-M3m.md`, Steps 1 and 6 of M3m.2.

* If `q` is orthogonal to every support vector, the support vectors do not contribute to
  `⟪∇R w, q⟫`; if `exp ⟪w, z i⟫ ≤ e` for the other samples then `|⟪∇R w, q⟫| ≤ e ‖q‖`.
* Summing the gradient steps: `|⟪w (T+1), q⟫| ≤ ‖q‖ + η ‖q‖ ∑_{t<T} e t`, where `e t` bounds
  `exp ⟪w (t+1), z i⟫` for the samples that are not support vectors.
* By `exists_decay`, `e t = K ((t+1) ^ (1+ε))⁻¹` works, and `∑ (t+1)^{-(1+ε)}` converges.
* If `w T = p + q` with `p` in the span of the support vectors, `⟪w T, q⟫ = ‖q‖²`.
-/
import ImplicitBias.M3m.Exponent
import Mathlib.Analysis.PSeries

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- `|⟪q, ∇R w⟫| ≤ e ‖q‖` when `q` is orthogonal to the support vectors and
`exp ⟪w, z i⟫ ≤ e` for every sample that is not a support vector. -/
theorem abs_inner_grad_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ q w : V}
    (hq : OrthToSupport z u₀ q) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ i, ¬ IsSupportVector z u₀ i → Real.exp (inner ℝ w (z i)) ≤ e) :
    |inner ℝ q (gradExpLoss z w)| ≤ e * ‖q‖ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [inner_gradExpLoss_right, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |Real.exp (inner ℝ w (z i)) * inner ℝ q (z i)| ≤ e * ‖q‖ := by
    intro i _
    by_cases h : IsSupportVector z u₀ i
    · rw [hq i h, mul_zero, abs_zero]
      exact mul_nonneg he0 (norm_nonneg q)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := abs_real_inner_le_norm q (z i)
      have h2 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg q)
      have h3 : |inner ℝ q (z i)| ≤ ‖q‖ := by linarith
      exact mul_le_mul (he i h) h3 (abs_nonneg _) he0
  have hs := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have h := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne'] at h
  exact h

/-- Summing the gradient steps against a vector orthogonal to the support vectors. Here
`e t` bounds `exp ⟪w (t + 1), z i⟫` for the samples that are not support vectors. -/
theorem abs_inner_gdExp_succ_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) {u₀ q : V} (hq : OrthToSupport z u₀ q) (e : ℕ → ℝ) (he0 : ∀ t, 0 ≤ e t)
    (he : ∀ t i, ¬ IsSupportVector z u₀ i →
      Real.exp (inner ℝ (gdExp z η (t + 1)) (z i)) ≤ e t) (T : ℕ) :
    |inner ℝ (gdExp z η (T + 1)) q| ≤ ‖q‖ + η * ‖q‖ * ∑ t ∈ Finset.range T, e t := by
  induction T with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero, add_zero]
    have h1 := abs_real_inner_le_norm (gdExp z η (0 + 1)) q
    have h2 := mul_le_mul_of_nonneg_right (norm_gdExp_one_le z hz hη hη1) (norm_nonneg q)
    rw [one_mul] at h2
    exact le_trans h1 h2
  | succ T ih =>
    rw [gdExp_succ, inner_sub_left, real_inner_smul_left, Finset.sum_range_succ]
    have hg := abs_inner_grad_le z hz hq (he0 T) (he T)
    rw [real_inner_comm] at hg
    obtain ⟨ih1, ih2⟩ := abs_le.mp ih
    obtain ⟨g1, g2⟩ := abs_le.mp hg
    have m1 := mul_le_mul_of_nonneg_left g1 hη.le
    have m2 := mul_le_mul_of_nonneg_left g2 hη.le
    rw [abs_le]
    constructor
    · nlinarith [ih1, m2]
    · nlinarith [ih2, m1]

/-- **M3m.2 is proved.** -/
theorem m3m_2 [FiniteDimensional ℝ V] (z : Fin n → V) : M3m_2 z := by
  unfold M3m_2
  intro hz hsep η hη hη1 u₀ hu₀
  obtain ⟨ε, K, hε, hK, hdec⟩ := exists_decay z hz hsep hη hη1 hu₀
  have hsum : Summable (fun t : ℕ => (((t : ℝ)) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum1 : Summable (fun t : ℕ => ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum
  have hf0 : ∀ t : ℕ, 0 ≤ ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    fun t => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hD0 : 0 ≤ K * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    mul_nonneg hK (tsum_nonneg hf0)
  have hD1 : 0 ≤ 1 + η * (K * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹) := by
    have h := mul_nonneg hη.le hD0
    linarith
  refine ⟨1 + η * (K * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹),
    fun T p q hp hq hdecomp => ?_⟩
  -- `⟪w T, q⟫ = ‖q‖²`
  have hpq : inner ℝ p q = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_supportSpan z hq (mem_supportSpan z hp)
  have hqq : inner ℝ (gdExp z η T) q = ‖q‖ ^ 2 := by
    rw [hdecomp, inner_add_left, hpq, zero_add, real_inner_self_eq_norm_sq]
  have hbound : ‖q‖ ^ 2
      ≤ ‖q‖ * (1 + η * (K * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹)) := by
    cases T with
    | zero =>
      rw [gdExp_zero, inner_zero_left] at hqq
      rw [← hqq]
      exact mul_nonneg (norm_nonneg q) hD1
    | succ T =>
      have h : |inner ℝ (gdExp z η (T + 1)) q|
          ≤ ‖q‖ + η * ‖q‖ * ∑ t ∈ Finset.range T, K * ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
        abs_inner_gdExp_succ_le z hz hη hη1 hq
          (fun t => K * ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹)
          (fun t => mul_nonneg hK (hf0 t))
          (fun t i hi => hdec (t + 1) (Nat.le_add_left 1 t) i hi) T
      have hsumeq : ∑ t ∈ Finset.range T, K * ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹
          = K * ∑ t ∈ Finset.range T, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      rw [hqq, hsumeq] at h
      have hpart := hsum1.sum_le_tsum (Finset.range T) (fun t _ => hf0 t)
      have h1 := le_trans (le_abs_self _) h
      have h2 := mul_le_mul_of_nonneg_left hpart
        (mul_nonneg (mul_nonneg hη.le (norm_nonneg q)) hK)
      nlinarith [h1, h2]
  by_cases hq0 : ‖q‖ = 0
  · rw [hq0]
    exact hD1
  · have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    rw [pow_two] at hbound
    exact le_of_mul_le_mul_left hbound hpos

end ImplicitBias
