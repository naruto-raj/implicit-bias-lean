/-
# M3n proofs, part 6: `w t = ŵ log t + ρ t` with `ρ` bounded (M3n.3)

Setting of `ImplicitBias/M3n/Growth.lean`, with a dual certificate `α` that is positive on
every support vector. Steps 6 to 8 of `docs/proof-M3n.md`, following M3m.

* `support_part_le` (as M3m.1, for an arbitrary vector `w` with a margin-gap bound): the
  part of `w - ⟪w, u₀⟫ u₀` in the span of the support vectors is bounded;
* `abs_inner_gradGen_le`, `abs_inner_gdGenFrom_add_le` (as in M3m.2): summing the gradient
  steps from a step `T` on, against a vector orthogonal to the support vectors;
* `exists_orth_part_le`: for `t` large, the part of `w t` orthogonal to the support vectors
  is bounded, by `exists_decay_gen` and the convergence of `∑ (j+1)^{-(1+ε)}`;
* `m3n_3`: both parts, the bound on `γ ⟪w t, u₀⟫ - log t`, and the finitely many early steps.
-/
import ImplicitBias.M3n.Decay
import ImplicitBias.M3m.Main
import Mathlib.Analysis.PSeries

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-! ### The part in the span of the support vectors -/

/-- For any `w` with `γ² (γ ‖w‖ - margin z w) ≤ C`: if `w - ⟪w, u₀⟫ u₀ = p + q` with `p` in
the span of the support vectors and `q` orthogonal to them, then
`κ γ² ‖p‖ ≤ 2 (∑ α) C`. -/
theorem support_part_le (z : Fin n → V) {u₀ : V} (hunit : ‖u₀‖ = 1) (hγ : 0 < margin z u₀)
    {α : Fin n → ℝ} {κ C : ℝ} (hC : 0 ≤ C) (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hκv : ∀ v : V, InSupportSpan z u₀ v → κ * ‖v‖ ≤ ∑ i, α i * |inner ℝ v (z i)|)
    (w : V) (h0 : margin z u₀ ^ 2 * (margin z u₀ * ‖w‖ - margin z w) ≤ C)
    {p q : V} (hp : InSupportSpan z u₀ p) (hq : OrthToSupport z u₀ q)
    (hdec : w - inner ℝ w u₀ • u₀ = p + q) :
    κ * margin z u₀ ^ 2 * ‖p‖ ≤ 2 * ((∑ i, α i) * C) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      α i * |inner ℝ p (z i)| = α i * |inner ℝ (w - inner ℝ w u₀ • u₀) (z i)| := by
    intro i _
    by_cases h : IsSupportVector z u₀ i
    · rw [hdec, inner_add_left, hq i h, add_zero]
    · rw [cert_eq_zero_of_not_support z hsl h, zero_mul, zero_mul]
  have hκp := hκv p hp
  rw [Finset.sum_congr rfl hterm] at hκp
  have hS := sum_abs_orth_le z hunit hγ hC hα hrep hsl w h0
  have h := mul_le_mul_of_nonneg_left hκp (sq_nonneg (margin z u₀))
  nlinarith [h, hS]

/-! ### The part orthogonal to the support vectors -/

theorem inner_gradGenLoss_right (φ' : ℝ → ℝ) (z : Fin n → V) (w v : V) :
    inner ℝ v (gradGenLoss φ' z w)
      = (n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ v (z i) := by
  unfold gradGenLoss
  rw [real_inner_smul_right, inner_sum]
  simp only [real_inner_smul_right]

/-- `|⟪q, G w⟫| ≤ e ‖q‖` when `q` is orthogonal to the support vectors and
`φ' ⟪w, z i⟫ ≤ e` for every sample that is not a support vector. -/
theorem abs_inner_gradGen_le (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ q w : V} (hq : OrthToSupport z u₀ q) {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ i, ¬ IsSupportVector z u₀ i → φ' (inner ℝ w (z i)) ≤ e) :
    |inner ℝ q (gradGenLoss φ' z w)| ≤ e * ‖q‖ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [inner_gradGenLoss_right, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |φ' (inner ℝ w (z i)) * inner ℝ q (z i)| ≤ e * ‖q‖ := by
    intro i _
    by_cases hi : IsSupportVector z u₀ i
    · rw [hq i hi, mul_zero, abs_zero]
      exact mul_nonneg he0 (norm_nonneg q)
    · rw [abs_mul, abs_of_pos (h.deriv_pos _)]
      have h1 := abs_real_inner_le_norm q (z i)
      have h2 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg q)
      have h3 : |inner ℝ q (z i)| ≤ ‖q‖ := by linarith
      exact mul_le_mul (he i hi) h3 (abs_nonneg _) he0
  have hs := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne'] at hm
  exact hm

/-- Summing the gradient steps from step `T` on, against a vector orthogonal to the support
vectors. Here `e j` bounds `φ' ⟪w (T + j), z i⟫` for the samples that are not support
vectors. -/
theorem abs_inner_gdGenFrom_add_le (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) {u₀ q : V} (hq : OrthToSupport z u₀ q)
    (w₀ : V) (T : ℕ) (e : ℕ → ℝ) (he0 : ∀ j, 0 ≤ e j)
    (he : ∀ j i, ¬ IsSupportVector z u₀ i →
      φ' (inner ℝ (gdGenFrom φ' z η w₀ (T + j)) (z i)) ≤ e j) (k : ℕ) :
    |inner ℝ (gdGenFrom φ' z η w₀ (T + k)) q|
      ≤ ‖gdGenFrom φ' z η w₀ T‖ * ‖q‖ + η * ‖q‖ * ∑ j ∈ Finset.range k, e j := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, add_zero]
    exact abs_real_inner_le_norm (gdGenFrom φ' z η w₀ T) q
  | succ k ih =>
    have e1 : gdGenFrom φ' z η w₀ (T + (k + 1))
        = gdGenFrom φ' z η w₀ (T + k)
          - η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ (T + k)) := rfl
    rw [e1, inner_sub_left, real_inner_smul_left, Finset.sum_range_succ]
    have hg := abs_inner_gradGen_le h z hz hq (he0 k) (he k)
    rw [real_inner_comm] at hg
    obtain ⟨ih1, ih2⟩ := abs_le.mp ih
    obtain ⟨g1, g2⟩ := abs_le.mp hg
    have m1 := mul_le_mul_of_nonneg_left g1 hη.le
    have m2 := mul_le_mul_of_nonneg_left g2 hη.le
    rw [abs_le]
    constructor
    · nlinarith [ih1, m2]
    · nlinarith [ih2, m1]

/-- **The part orthogonal to the support vectors is bounded, for `t` large.** -/
theorem exists_orth_part_le [FiniteDimensional ℝ V] (h : IsTailLoss φ φ' a c K)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) (hsep : Separable z) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (htend : Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0))
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) :
    ∃ (T : ℕ) (Dq : ℝ), ∀ (t : ℕ), T ≤ t → ∀ P q : V, InSupportSpan z u₀ P →
      OrthToSupport z u₀ q → gdGenFrom φ' z η w₀ t = P + q → ‖q‖ ≤ Dq := by
  obtain ⟨T, ε, Kd, hT, hε, hKd, hdec⟩ := exists_decay_gen h z hz hsep hη htend hu₀
  have hsum : Summable (fun t : ℕ => (((t : ℝ)) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum1 : Summable (fun t : ℕ => ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹) :=
    (summable_nat_add_iff 1).mpr hsum
  have hf0 : ∀ t : ℕ, 0 ≤ ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    fun t => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hD0 : 0 ≤ Kd * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    mul_nonneg hKd (tsum_nonneg hf0)
  have hD1 : 0 ≤ ‖gdGenFrom φ' z η w₀ T‖
      + η * (Kd * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹) := by
    have h1 := mul_nonneg hη.le hD0
    have h2 := norm_nonneg (gdGenFrom φ' z η w₀ T)
    linarith
  -- the decay, re-indexed from step `T`
  have hej : ∀ j i, ¬ IsSupportVector z u₀ i →
      φ' (inner ℝ (gdGenFrom φ' z η w₀ (T + j)) (z i))
        ≤ Kd * ((((j + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ := by
    intro j i hi
    have h1 := hdec (T + j) (Nat.le_add_right T j) i hi
    have hle : (((j + 1 : ℕ) : ℝ)) ≤ (((T + j : ℕ) : ℝ)) := Nat.cast_le.mpr (by omega)
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg (j + 1)) hle (by linarith : 0 ≤ 1 + ε)
    have hpos : 0 < (((j + 1 : ℕ) : ℝ)) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) _
    exact le_trans h1 (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hpow) hKd)
  refine ⟨T, ‖gdGenFrom φ' z η w₀ T‖
      + η * (Kd * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹),
    fun t ht P q hP hq hdecomp => ?_⟩
  have hpq : inner ℝ P q = 0 := by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_supportSpan z hq (mem_supportSpan z hP)
  have hqq : inner ℝ (gdGenFrom φ' z η w₀ t) q = ‖q‖ ^ 2 := by
    rw [hdecomp, inner_add_left, hpq, zero_add, real_inner_self_eq_norm_sq]
  have et : T + (t - T) = t := by omega
  have hs : |inner ℝ (gdGenFrom φ' z η w₀ (T + (t - T))) q|
      ≤ ‖gdGenFrom φ' z η w₀ T‖ * ‖q‖
        + η * ‖q‖ * ∑ j ∈ Finset.range (t - T), Kd * ((((j + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    abs_inner_gdGenFrom_add_le h z hz hη hq w₀ T
      (fun j => Kd * ((((j + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹)
      (fun j => mul_nonneg hKd (hf0 j)) hej (t - T)
  have hsumeq : ∑ j ∈ Finset.range (t - T), Kd * ((((j + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹
      = Kd * ∑ j ∈ Finset.range (t - T), ((((j + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹ :=
    (Finset.mul_sum _ _ _).symm
  rw [et, hqq, hsumeq] at hs
  have hpart := hsum1.sum_le_tsum (Finset.range (t - T)) (fun j _ => hf0 j)
  have h1 := le_trans (le_abs_self _) hs
  have h2 := mul_le_mul_of_nonneg_left hpart
    (mul_nonneg (mul_nonneg hη.le (norm_nonneg q)) hKd)
  have hbound : ‖q‖ ^ 2 ≤ ‖q‖ * (‖gdGenFrom φ' z η w₀ T‖
      + η * (Kd * ∑' t : ℕ, ((((t + 1 : ℕ) : ℝ)) ^ (1 + ε))⁻¹)) := by
    nlinarith [h1, h2]
  by_cases hq0 : ‖q‖ = 0
  · rw [hq0]
    exact hD1
  · have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
    rw [pow_two] at hbound
    exact le_of_mul_le_mul_left hbound hpos

/-! ### M3n.3 -/

/-- **M3n.3 is proved.** -/
theorem m3n_3 [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_3 z := by
  unfold M3n_3
  intro φ φ' a c K h hz hsep w₀ η hη htend u₀ hu₀ α hα hrep hsl hpos
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  obtain ⟨κ, hκ, hκv⟩ := m3m_0 z u₀ α hα hpos
  obtain ⟨T₁, D, _, hg⟩ := exists_growth h z hz hsep hη htend hu₀
  obtain ⟨T₂, Dq, hDq⟩ := exists_orth_part_le h z hz hsep hη htend hu₀
  haveI : CompleteSpace (supportSpan z u₀) := FiniteDimensional.completeSpace ℝ _
  have hu₀span := inSupportSpan_self z hrep hsl
  obtain ⟨D', hD'⟩ := exists_bound_of_eventually
    (fun t => ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖) (max T₁ T₂)
    (margin z u₀
        * (2 * ((∑ i, α i) * (margin z u₀ ^ 2 * (2 * D))) / (κ * margin z u₀ ^ 2) + Dq)
      + D)
    (fun t ht => by
      show ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ _
      have ht1 : T₁ ≤ t := le_trans (le_max_left _ _) ht
      have ht2 : T₂ ≤ t := le_trans (le_max_right _ _) ht
      obtain ⟨g1, g2⟩ := hg t ht1
      have hm := margin_le_mul_inner z hsep hu₀ (gdGenFrom φ' z η w₀ t)
      have hN := real_inner_le_norm (gdGenFrom φ' z η w₀ t) u₀
      rw [hu₀.1, mul_one] at hN
      have hγN := mul_le_mul_of_nonneg_left hN hγ.le
      have hD0 : 0 ≤ D := by linarith
      have hab : |margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ t) u₀ - Real.log (t : ℝ)| ≤ D :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have h0 : margin z u₀ ^ 2
          * (margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - margin z (gdGenFrom φ' z η w₀ t))
          ≤ margin z u₀ ^ 2 * (2 * D) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ2.le
      have hC : 0 ≤ margin z u₀ ^ 2 * (2 * D) := mul_nonneg hγ2.le (by linarith)
      -- orthogonal decomposition of `w t`
      obtain ⟨P, hP, q, hq, hw⟩ :=
        Submodule.exists_add_mem_mem_orthogonal (K := supportSpan z u₀)
          (gdGenFrom φ' z η w₀ t)
      have hPspan : InSupportSpan z u₀ P := inSupportSpan_of_mem z hP
      have hqorth : OrthToSupport z u₀ q := by
        unfold OrthToSupport
        intro i hi
        have hmem : z i ∈ supportSpan z u₀ := by
          unfold supportSpan
          exact Submodule.subset_span ⟨i, hi, rfl⟩
        have hin := ((supportSpan z u₀).mem_orthogonal q).mp hq (z i) hmem
        rw [real_inner_comm] at hin
        exact hin
      have hqD := hDq t ht2 P q hPspan hqorth hw
      have hpspan : InSupportSpan z u₀ (P - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀) :=
        inSupportSpan_of_mem z
          (Submodule.sub_mem _ hP (Submodule.smul_mem _ _ (mem_supportSpan z hu₀span)))
      have hdec : gdGenFrom φ' z η w₀ t - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀
          = (P - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀) + q := by
        rw [sub_add_eq_add_sub, ← hw]
      have hp := support_part_le z hu₀.1 hγ hC hα hrep hsl hκv (gdGenFrom φ' z η w₀ t) h0
        hpspan hqorth hdec
      have hn := norm_smul_sub_smul_le hu₀.1 hγ (Real.log (t : ℝ)) (gdGenFrom φ' z η w₀ t)
      have htri : ‖gdGenFrom φ' z η w₀ t - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀‖
          ≤ ‖P - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀‖ + ‖q‖ := by
        rw [hdec]
        exact norm_add_le _ _
      have hpb : ‖P - inner ℝ (gdGenFrom φ' z η w₀ t) u₀ • u₀‖
          ≤ 2 * ((∑ i, α i) * (margin z u₀ ^ 2 * (2 * D))) / (κ * margin z u₀ ^ 2) := by
        rw [le_div_iff₀ (mul_pos hκ hγ2)]
        linarith [hp]
      have h1 := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hpb hqD)) hγ.le
      linarith [hn, h1, hab])
  exact ⟨D', fun t _ => hD' t⟩

end ImplicitBias
