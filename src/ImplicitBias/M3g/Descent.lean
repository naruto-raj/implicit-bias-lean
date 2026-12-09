/-
# M3g proofs, part 4: the loss tends to zero (M3g.0)

Fix a loss `φ` in the class, with derivative `φ'` and constants `a`, `c`, `K`. Write `R w`
for `genLoss φ z w`, `Ḡ w` for `genLoss φ' z w` (the average of `φ'`), `G w` for the
gradient, `γ` for the maximal margin. Assume `‖z i‖ ≤ 1`.

* each sample has `φ ≤ n R`; so if `2 c n R ≤ 1` then `c φ ≤ 1/2` at every sample, and the
  tail condition gives `φ' ≤ 2 φ` and `2 φ ≤ 3 φ'`; averaging, `Ḡ ≤ 2 R` and `2 R ≤ 3 Ḡ`;
* `‖G‖ ≤ Ḡ` and `γ Ḡ ≤ ‖G‖`, as for the exponential loss;
* smoothness: `R (w + v) ≤ R w + ⟪G w, v⟫ + K ‖v‖² Ḡ w` for `‖v‖ ≤ 1`;
* one step: if `2 c n R ≤ 1`, `2 η R ≤ 1` and `8 K η R ≤ 3` then
  `R (w - η G) ≤ R - (η/4) ‖G‖²`;
* so the loss does not increase, the three conditions persist, and
  `R_{t+1} ≤ R_t - (η γ² / 9) R_t²`, which gives `R_t → 0`.
-/
import ImplicitBias.M3a.Existence
import ImplicitBias.M3a.Loss
import ImplicitBias.M3c.Generic
import ImplicitBias.M3g.Basic
import ImplicitBias.M3g.Instances

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-! ### Pointwise comparison of `φ'` and `φ` -/

/-- If `c φ ≤ 1/2` then `φ' ≤ 2 φ`. -/
theorem IsTailLoss.deriv_le_two_mul (h : IsTailLoss φ φ' a c K) {s : ℝ}
    (hs : c * φ s ≤ 1 / 2) : φ' s ≤ 2 * φ s := by
  have t := abs_le.mp (h.tail s)
  have m : c * φ s * φ' s ≤ 1 / 2 * φ' s :=
    mul_le_mul_of_nonneg_right hs (h.deriv_pos s).le
  nlinarith [t.1, t.2, m]

/-- If `c φ ≤ 1/2` then `2 φ ≤ 3 φ'`. -/
theorem IsTailLoss.two_mul_le_deriv (h : IsTailLoss φ φ' a c K) {s : ℝ}
    (hs : c * φ s ≤ 1 / 2) : 2 * φ s ≤ 3 * φ' s := by
  have t := abs_le.mp (h.tail s)
  have m : c * φ s * φ' s ≤ 1 / 2 * φ' s :=
    mul_le_mul_of_nonneg_right hs (h.deriv_pos s).le
  nlinarith [t.1, t.2, m]

/-! ### The averaged loss -/

/-- The loss is positive. -/
theorem genLoss_pos [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V) :
    0 < genLoss φ z w := by
  unfold genLoss
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hs : 0 < ∑ i : Fin n, φ (inner ℝ w (z i)) :=
    Finset.sum_pos (fun i _ => h.pos _)
      ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  exact mul_pos (inv_pos.mpr hn) hs

/-- Each sample has loss at most `n R`. -/
theorem le_natCast_mul_genLoss [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (i : Fin n) : φ (inner ℝ w (z i)) ≤ (n : ℝ) * genLoss φ z w := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hle : φ (inner ℝ w (z i)) ≤ ∑ j, φ (inner ℝ w (z j)) :=
    Finset.single_le_sum (f := fun j => φ (inner ℝ w (z j)))
      (fun j _ => (h.pos _).le) (Finset.mem_univ i)
  unfold genLoss
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact hle

/-- If `2 c n R ≤ 1` then `c φ ≤ 1/2` at every sample. -/
theorem c_mul_le_half [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) (i : Fin n) :
    c * φ (inner ℝ w (z i)) ≤ 1 / 2 := by
  have hm := mul_le_mul_of_nonneg_left (le_natCast_mul_genLoss h z w i) h.c_nonneg
  linarith

/-- If `2 c n R ≤ 1` then `Ḡ ≤ 2 R`. -/
theorem genLoss_deriv_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) :
    genLoss φ' z w ≤ 2 * genLoss φ z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ' (inner ℝ w (z i)) ≤ 2 * φ (inner ℝ w (z i)) :=
    fun i _ => h.deriv_le_two_mul (c_mul_le_half h z w hc i)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  unfold genLoss
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-- If `2 c n R ≤ 1` then `2 R ≤ 3 Ḡ`. -/
theorem two_mul_genLoss_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) :
    2 * genLoss φ z w ≤ 3 * genLoss φ' z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      2 * φ (inner ℝ w (z i)) ≤ 3 * φ' (inner ℝ w (z i)) :=
    fun i _ => h.two_mul_le_deriv (c_mul_le_half h z w hc i)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold genLoss
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-! ### The gradient -/

/-- `‖G w‖ ≤ Ḡ w`. -/
theorem norm_gradGenLoss_le (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) (w : V) : ‖gradGenLoss φ' z w‖ ≤ genLoss φ' z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  unfold gradGenLoss genLoss
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  refine mul_le_mul_of_nonneg_left ?_ hn
  calc ‖∑ i, φ' (inner ℝ w (z i)) • z i‖
      ≤ ∑ i, ‖φ' (inner ℝ w (z i)) • z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, φ' (inner ℝ w (z i)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h.deriv_pos _)]
        calc φ' (inner ℝ w (z i)) * ‖z i‖
            ≤ φ' (inner ℝ w (z i)) * 1 :=
              mul_le_mul_of_nonneg_left (hz i) (h.deriv_pos _).le
          _ = φ' (inner ℝ w (z i)) := mul_one _

/-- `margin z u * Ḡ w ≤ -⟪u, G w⟫` for every `u`. -/
theorem margin_mul_genLoss_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (u w : V) : margin z u * genLoss φ' z w ≤ -inner ℝ u (gradGenLoss φ' z w) := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      margin z u * φ' (inner ℝ w (z i))
        ≤ -inner ℝ u (φ' (inner ℝ w (z i)) • z i) := by
    intro i _
    rw [real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left (margin_le z u i) (h.deriv_pos (inner ℝ w (z i))).le]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  unfold gradGenLoss genLoss
  rw [real_inner_smul_right, inner_sum]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-- `γ Ḡ w ≤ ‖G w‖`. -/
theorem margin_mul_genLoss_le_norm [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (w : V) :
    margin z u₀ * genLoss φ' z w ≤ ‖gradGenLoss φ' z w‖ := by
  have h1 := margin_mul_genLoss_le h z u₀ w
  have h2 := abs_real_inner_le_norm u₀ (gradGenLoss φ' z w)
  have h3 := neg_abs_le (inner ℝ u₀ (gradGenLoss φ' z w))
  obtain ⟨hnorm, _⟩ := hu₀
  rw [hnorm, one_mul] at h2
  linarith

/-! ### Smoothness and one step of gradient descent -/

/-- For `‖v‖ ≤ 1`, `R (w + v) ≤ R w + ⟪G w, v⟫ + K ‖v‖² Ḡ w`. -/
theorem genLoss_add_le (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1)
    (w v : V) (hv : ‖v‖ ≤ 1) :
    genLoss φ z (w + v)
      ≤ genLoss φ z w + inner ℝ (gradGenLoss φ' z w) v + K * ‖v‖ ^ 2 * genLoss φ' z w := by
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ (w + v) (z i))
        ≤ φ (inner ℝ w (z i)) + inner ℝ (φ' (inner ℝ w (z i)) • z i) v
          + K * ‖v‖ ^ 2 * φ' (inner ℝ w (z i)) := by
    intro i _
    have h1 := abs_real_inner_le_norm v (z i)
    have h2 : ‖v‖ * ‖z i‖ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    have h3 : |inner ℝ v (z i)| ≤ ‖v‖ := by linarith
    have hs : |inner ℝ v (z i)| ≤ 1 := le_trans h3 hv
    have hs2 : (inner ℝ v (z i)) ^ 2 ≤ ‖v‖ ^ 2 := by
      calc (inner ℝ v (z i)) ^ 2 = |inner ℝ v (z i)| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hsm := h.smooth (inner ℝ w (z i)) (inner ℝ v (z i)) hs
    have hpos : 0 ≤ K * φ' (inner ℝ w (z i)) :=
      mul_nonneg h.K_nonneg (h.deriv_pos _).le
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    nlinarith [hsm, mul_le_mul_of_nonneg_left hs2 hpos]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold genLoss gradGenLoss
  rw [real_inner_smul_left, sum_inner]
  nlinarith [mul_le_mul_of_nonneg_left hsum hn]

/-- **One step of gradient descent.** If `2 c n R ≤ 1`, `2 η R ≤ 1` and `8 K η R ≤ 3` then
`R (w - η G w) ≤ R w - (η/4) ‖G w‖²`. -/
theorem genLoss_step_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) (h2 : 2 * η * genLoss φ z w ≤ 1)
    (hK : 8 * K * η * genLoss φ z w ≤ 3) :
    genLoss φ z (w - η • gradGenLoss φ' z w)
      ≤ genLoss φ z w - η / 4 * ‖gradGenLoss φ' z w‖ ^ 2 := by
  have hG := norm_gradGenLoss_le h z hz w
  have hG2 := genLoss_deriv_le h z w hc
  have e2 : ‖-(η • gradGenLoss φ' z w)‖ = η * ‖gradGenLoss φ' z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have hv : ‖-(η • gradGenLoss φ' z w)‖ ≤ 1 := by
    rw [e2]
    have hmul := mul_le_mul_of_nonneg_left (le_trans hG hG2) hη.le
    linarith
  have e1 : inner ℝ (gradGenLoss φ' z w) (-(η • gradGenLoss φ' z w))
      = -(η * ‖gradGenLoss φ' z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs := genLoss_add_le h z hz w (-(η • gradGenLoss φ' z w)) hv
  rw [← sub_eq_add_neg w (η • gradGenLoss φ' z w), e1, e2] at hs
  have hKη : 0 ≤ K * η := mul_nonneg h.K_nonneg hη.le
  have hKG : K * η * genLoss φ' z w ≤ 3 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hG2 hKη
    linarith
  have hp : 0 ≤ η * ‖gradGenLoss φ' z w‖ ^ 2 := mul_nonneg hη.le (sq_nonneg _)
  nlinarith [hs, mul_le_mul_of_nonneg_left hKG hp]

/-! ### Along gradient descent -/

/-- A bound `k R₀ ≤ b` with `k ≥ 0` passes to any `R ≤ R₀`. -/
theorem mul_le_of_le_start {k R R₀ b : ℝ} (hk : 0 ≤ k) (hR : R ≤ R₀) (h : k * R₀ ≤ b) :
    k * R ≤ b :=
  le_trans (mul_le_mul_of_nonneg_left hR hk) h

/-- The loss along gradient descent never exceeds its starting value. -/
theorem genLoss_gdGenFrom_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1) (h2 : 2 * η * genLoss φ z w₀ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₀ ≤ 3) (t : ℕ) :
    genLoss φ z (gdGenFrom φ' z η w₀ t) ≤ genLoss φ z w₀ := by
  induction t with
  | zero => exact le_of_eq (by rw [gdGenFrom_zero])
  | succ t ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hc' := mul_le_of_le_start
      (mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn) ih hc
    have h2' := mul_le_of_le_start (mul_nonneg (by norm_num) hη.le) ih h2
    have hK' := mul_le_of_le_start
      (mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) hη.le) ih hK
    have hstep := genLoss_step_le h z hz hη (gdGenFrom φ' z η w₀ t) hc' h2' hK'
    rw [← gdGenFrom_succ] at hstep
    have hp : 0 ≤ η / 4 * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Descent in terms of the loss alone.** `R_{t+1} ≤ R_t - (η γ² / 9) R_t²`. -/
theorem genLoss_gdGenFrom_succ_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1) (h2 : 2 * η * genLoss φ z w₀ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₀ ≤ 3) (t : ℕ) :
    genLoss φ z (gdGenFrom φ' z η w₀ (t + 1))
      ≤ genLoss φ z (gdGenFrom φ' z η w₀ t)
        - η * margin z u₀ ^ 2 / 9 * genLoss φ z (gdGenFrom φ' z η w₀ t) ^ 2 := by
  have ih := genLoss_gdGenFrom_le h z hz hη hc h2 hK t
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc' := mul_le_of_le_start
    (mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn) ih hc
  have h2' := mul_le_of_le_start (mul_nonneg (by norm_num) hη.le) ih h2
  have hK' := mul_le_of_le_start
    (mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) hη.le) ih hK
  have hstep := genLoss_step_le h z hz hη (gdGenFrom φ' z η w₀ t) hc' h2' hK'
  rw [← gdGenFrom_succ] at hstep
  have hB := margin_mul_genLoss_le_norm h z hu₀ (gdGenFrom φ' z η w₀ t)
  have hlow := two_mul_genLoss_le h z (gdGenFrom φ' z η w₀ t) hc'
  have hR0 := (genLoss_pos h z (gdGenFrom φ' z η w₀ t)).le
  have hx : margin z u₀ * (2 / 3 * genLoss φ z (gdGenFrom φ' z η w₀ t))
      ≤ ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hlow hγ.le]
  have hsq : (margin z u₀ * (2 / 3 * genLoss φ z (gdGenFrom φ' z η w₀ t))) ^ 2
      ≤ ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le (mul_nonneg (by norm_num) hR0)) hx 2
  have hη4 : 0 ≤ η / 4 := by linarith
  nlinarith [hstep, mul_le_mul_of_nonneg_left hsq hη4]

/-- **The loss tends to zero along gradient descent.** -/
theorem tendsto_genLoss_gdGenFrom [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1) (h2 : 2 * η * genLoss φ z w₀ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₀ ≤ 3) :
    Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) := by
  have hpos : 0 < η * margin z u₀ ^ 2 / 9 :=
    div_pos (mul_pos hη (pow_pos hγ 2)) (by norm_num)
  exact tendsto_zero_of_sub_sq (R := fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) hpos
    (fun t => genLoss_pos h z (gdGenFrom φ' z η w₀ t))
    (fun t => genLoss_gdGenFrom_succ_le h z hz hu₀ hγ hη hc h2 hK t)

/-- **M3g.0 is proved.** -/
theorem m3g_0 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3g_0 z :=
  fun _ _ _ _ _ h hz hsep _ _ hη hc h2 hK => by
    obtain ⟨u₀, hu₀, hγ⟩ := exists_isMaxMarginDir z hsep
    exact tendsto_genLoss_gdGenFrom h z hz hu₀ hγ hη hc h2 hK

end ImplicitBias
