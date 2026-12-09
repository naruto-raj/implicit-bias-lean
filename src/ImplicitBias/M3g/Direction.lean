/-
# M3g proofs, part 5: the direction converges (M3g.1)

Notation as in `ImplicitBias/M3g/Descent.lean`; `m = 2 c n`. Assume `‖z i‖ ≤ 1` and the
three conditions of M3g.0 at the starting point.

* refined comparison: `R ≤ Ḡ + m R²` (from the tail condition and `φ' ≤ 2 φ`, `φ ≤ n R`);
* the potential `γ² log R_t + γ³ ‖w_t‖ + (8 K η + 6 m) R_t` does not increase;
* once `n R_t < a`, every sample has `⟪w_t, z i⟫ < 0`, and the lower bound of the class
  gives `log a - log (n R_t) ≤ margin z w_t`;
* so from some step `T` on, `γ ‖w_t‖ - C ≤ margin z w_t`; also `exp (-‖w_t‖) ≤ (n / a) R_t`;
* `tendsto_direction_of_margin`, applied to the sequence shifted by `T`, finishes.
-/
import ImplicitBias.M3a.Direction
import ImplicitBias.M3g.Descent

open Filter Topology

namespace ImplicitBias

/-- One step of the potential argument for a loss in the class. `D` stands for the average
of `φ'`, `m` for `2 c n`, `L` for `log R' - log R`, `g` for the gradient norm, `a`, `a'` for
the norms of consecutive iterates. -/
theorem potential_stepG {γ η R R' g a a' L D m K : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (hR : 0 < R) (hg : 0 ≤ g) (hK : 0 ≤ K) (hm : 0 ≤ m) (hL : R * L ≤ R' - R)
    (h1 : R' ≤ R + -(η * g ^ 2) + K * (η * g) ^ 2 * D)
    (h2 : R' ≤ R - η / 4 * g ^ 2) (h3 : γ * D ≤ g) (hD1 : D ≤ 2 * R)
    (hD2 : R ≤ D + m * R ^ 2) (hD3 : 2 * R ≤ 3 * D) (h5 : a' ≤ a + η * g) :
    γ ^ 2 * L + γ ^ 3 * (a' - a) + (8 * K * η + 6 * m) * (R' - R) ≤ 0 := by
  have hγ2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ21 : γ ^ 2 ≤ 1 := by nlinarith
  have hD0 : 0 ≤ D := by linarith
  have hA := mul_le_mul_of_nonneg_left hL hγ2
  have hB := mul_le_mul_of_nonneg_left h1 hγ2
  have h5' : a' - a ≤ η * g := by linarith
  have hC := mul_le_mul_of_nonneg_left h5' (mul_nonneg (pow_nonneg hγ.le 3) hR.le)
  have hx : γ * R ≤ g + γ * m * R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hD2 hγ.le]
  have hDd := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hγ2 hη.le) hg)
  have hAc : 0 ≤ 8 * K * η + 6 * m := by
    have := mul_nonneg hK hη.le
    linarith
  have hE := mul_le_mul_of_nonneg_left h2 (mul_nonneg hAc hR.le)
  have hγD : γ ^ 2 * D ≤ 2 * R := by
    nlinarith [mul_le_mul_of_nonneg_right hγ21 hD0]
  have hF := mul_le_mul_of_nonneg_left hγD
    (mul_nonneg (mul_nonneg hK (sq_nonneg η)) (sq_nonneg g))
  have hy : γ ^ 3 * R ≤ 3 / 2 * g := by
    have hγR : 0 ≤ γ * R := mul_nonneg hγ.le hR.le
    nlinarith [mul_le_mul_of_nonneg_right hγ21 hγR, mul_le_mul_of_nonneg_left hD3 hγ.le]
  have hG := mul_le_mul_of_nonneg_left hy
    (mul_nonneg (mul_nonneg (mul_nonneg hm hη.le) hR.le) hg)
  have key : R * (γ ^ 2 * L + γ ^ 3 * (a' - a) + (8 * K * η + 6 * m) * (R' - R)) ≤ R * 0 := by
    nlinarith [hA, hB, hC, hDd, hE, hF, hG]
  exact le_of_mul_le_mul_left key hR

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-- `n` times the average of `ψ` is the plain sum. -/
theorem natCast_mul_genLoss [NeZero n] (ψ : ℝ → ℝ) (z : Fin n → V) (w : V) :
    (n : ℝ) * genLoss ψ z w = ∑ i, ψ (inner ℝ w (z i)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  unfold genLoss
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- **Refined comparison.** If `2 c n R ≤ 1` then `R ≤ Ḡ + 2 c n R²`. -/
theorem genLoss_le_deriv_add [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) :
    genLoss φ z w ≤ genLoss φ' z w + 2 * c * (n : ℝ) * genLoss φ z w ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ w (z i))
        ≤ φ' (inner ℝ w (z i))
          + 2 * c * ((n : ℝ) * genLoss φ z w) * φ (inner ℝ w (z i)) := by
    intro i _
    have t := (abs_le.mp (h.tail (inner ℝ w (z i)))).2
    have hd := h.deriv_le_two_mul (c_mul_le_half h z w hc i)
    have hle := le_natCast_mul_genLoss h z w i
    have hp := (h.pos (inner ℝ w (z i))).le
    have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hp) h.c_nonneg
    have p2 := mul_le_mul_of_nonneg_left hle
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.c_nonneg) hp)
    nlinarith [t, p1, p2]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← natCast_mul_genLoss φ z w,
    ← natCast_mul_genLoss φ' z w] at hsum
  have key : (n : ℝ) * genLoss φ z w
      ≤ (n : ℝ) * (genLoss φ' z w + 2 * c * (n : ℝ) * genLoss φ z w ^ 2) := by
    nlinarith [hsum]
  exact le_of_mul_le_mul_left key hn

/-- One step of gradient descent, sharp form:
`R (w - η G) ≤ R - η ‖G‖² + K (η ‖G‖)² Ḡ`. -/
theorem genLoss_step_le' [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {η : ℝ} (hη : 0 < η) (w : V)
    (hc : 2 * c * (n : ℝ) * genLoss φ z w ≤ 1) (h2 : 2 * η * genLoss φ z w ≤ 1) :
    genLoss φ z (w - η • gradGenLoss φ' z w)
      ≤ genLoss φ z w + -(η * ‖gradGenLoss φ' z w‖ ^ 2)
        + K * (η * ‖gradGenLoss φ' z w‖) ^ 2 * genLoss φ' z w := by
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
  exact hs

/-- **The potential does not increase.** Along gradient descent,
`γ² log R_t + γ³ ‖w_t‖ + (8 K η + 12 c n) R_t` stays below its value at `w₀`. -/
theorem potential_gdGenFrom_le [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀) (hγ : 0 < margin z u₀)
    {η : ℝ} (hη : 0 < η) {w₀ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1) (h2 : 2 * η * genLoss φ z w₀ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₀ ≤ 3) (t : ℕ) :
    margin z u₀ ^ 2 * Real.log (genLoss φ z (gdGenFrom φ' z η w₀ t))
        + margin z u₀ ^ 3 * ‖gdGenFrom φ' z η w₀ t‖
        + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z (gdGenFrom φ' z η w₀ t)
      ≤ margin z u₀ ^ 2 * Real.log (genLoss φ z w₀)
        + margin z u₀ ^ 3 * ‖w₀‖ + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z w₀ := by
  have hγ1 := margin_le_one z hz hu₀
  induction t with
  | zero => exact le_of_eq (by rw [gdGenFrom_zero])
  | succ t ih =>
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle := genLoss_gdGenFrom_le h z hz hη hc h2 hK t
    have hm : 0 ≤ 2 * c * (n : ℝ) := mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn
    have hc' := mul_le_of_le_start hm hle hc
    have h2' := mul_le_of_le_start (mul_nonneg (by norm_num) hη.le) hle h2
    have hK' := mul_le_of_le_start
      (mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) hη.le) hle hK
    have hR := genLoss_pos h z (gdGenFrom φ' z η w₀ t)
    have hR' := genLoss_pos h z (gdGenFrom φ' z η w₀ (t + 1))
    have h1 := genLoss_step_le' h z hz hη (gdGenFrom φ' z η w₀ t) hc' h2'
    rw [← gdGenFrom_succ] at h1
    have h2s := genLoss_step_le h z hz hη (gdGenFrom φ' z η w₀ t) hc' h2' hK'
    rw [← gdGenFrom_succ] at h2s
    have h3 := margin_mul_genLoss_le_norm h z hu₀ (gdGenFrom φ' z η w₀ t)
    have hD1 := genLoss_deriv_le h z (gdGenFrom φ' z η w₀ t) hc'
    have hD2 := genLoss_le_deriv_add h z (gdGenFrom φ' z η w₀ t) hc'
    have hD3 := two_mul_genLoss_le h z (gdGenFrom φ' z η w₀ t) hc'
    have h5 : ‖gdGenFrom φ' z η w₀ (t + 1)‖
        ≤ ‖gdGenFrom φ' z η w₀ t‖ + η * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ := by
      rw [gdGenFrom_succ]
      have hns := norm_sub_le (gdGenFrom φ' z η w₀ t)
        (η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ t))
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hη] at hns
    have hstep := potential_stepG hγ hγ1 hη hR (norm_nonneg _) h.K_nonneg hm
      (mul_log_sub_le hR hR') h1 h2s h3 hD1 hD2 hD3 h5
    linarith

/-- Once `n R < a`, the margin is at least `log a - log (n R)`. -/
theorem log_sub_log_le_margin [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V) (w : V)
    (hlt : (n : ℝ) * genLoss φ z w < a) :
    Real.log a - Real.log ((n : ℝ) * genLoss φ z w) ≤ margin z w := by
  rw [le_margin_iff]
  intro i
  have hl := h.lower (inner ℝ w (z i))
  have hle := le_natCast_mul_genLoss h z w i
  have hlt1 : a * Real.exp (min (inner ℝ w (z i)) 0) < a * 1 := by
    rw [mul_one]
    linarith
  have he : Real.exp (min (inner ℝ w (z i)) 0) < 1 := lt_of_mul_lt_mul_left hlt1 h.a_pos.le
  rw [← Real.exp_zero, Real.exp_lt_exp] at he
  have hs : inner ℝ w (z i) < 0 := by
    rcases min_lt_iff.mp he with h' | h'
    · exact h'
    · exact absurd h' (lt_irrefl 0)
  rw [min_eq_left hs.le] at hl
  have hlog := Real.log_le_log (mul_pos h.a_pos (Real.exp_pos (inner ℝ w (z i))))
    (le_trans hl hle)
  rw [Real.log_mul h.a_pos.ne' (Real.exp_pos (inner ℝ w (z i))).ne', Real.log_exp] at hlog
  linarith

/-- The loss is at least `(a / n) exp (-‖w‖)`. -/
theorem exp_neg_norm_le_genLoss [NeZero n] (h : IsTailLoss φ φ' a c K) (z : Fin n → V)
    (hz : ∀ i, ‖z i‖ ≤ 1) (w : V) :
    Real.exp (-‖w‖) ≤ a⁻¹ * ((n : ℝ) * genLoss φ z w) := by
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have h1 := abs_real_inner_le_norm w (z i0)
  have h2 : ‖w‖ * ‖z i0‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left (hz i0) (norm_nonneg _)
  have h3 := neg_abs_le (inner ℝ w (z i0))
  have hmin : -‖w‖ ≤ min (inner ℝ w (z i0)) 0 :=
    le_min (by linarith) (by linarith [norm_nonneg w])
  have he := Real.exp_le_exp.mpr hmin
  have hl := h.lower (inner ℝ w (z i0))
  have hle := le_natCast_mul_genLoss h z w i0
  have hm := mul_le_mul_of_nonneg_left he h.a_pos.le
  have key : a * Real.exp (-‖w‖) ≤ (n : ℝ) * genLoss φ z w := by linarith
  calc Real.exp (-‖w‖) = a⁻¹ * (a * Real.exp (-‖w‖)) := by
        rw [inv_mul_cancel_left₀ h.a_pos.ne']
    _ ≤ a⁻¹ * ((n : ℝ) * genLoss φ z w) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr h.a_pos.le)

/-- **Margin of the iterates**, at any step with `n R_t < a`:
`γ ‖w_t‖ - C ≤ margin z w_t`, with `C = |P| / γ² + log n + |log a|` and `P` the starting
value of the potential. -/
theorem mul_norm_gdGenFrom_sub_le_margin [NeZero n] (h : IsTailLoss φ φ' a c K)
    (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    (hγ : 0 < margin z u₀) {η : ℝ} (hη : 0 < η) {w₀ : V}
    (hc : 2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1) (h2 : 2 * η * genLoss φ z w₀ ≤ 1)
    (hK : 8 * K * η * genLoss φ z w₀ ≤ 3) (t : ℕ)
    (hlt : (n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t) < a) :
    margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖
        - (|margin z u₀ ^ 2 * Real.log (genLoss φ z w₀) + margin z u₀ ^ 3 * ‖w₀‖
              + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z w₀| / margin z u₀ ^ 2
          + Real.log (n : ℝ) + |Real.log a|)
      ≤ margin z (gdGenFrom φ' z η w₀ t) := by
  have hpot := potential_gdGenFrom_le h z hz hu₀ hγ hη hc h2 hK t
  have hR := genLoss_pos h z (gdGenFrom φ' z η w₀ t)
  have hmar := log_sub_log_le_margin h z (gdGenFrom φ' z η w₀ t) hlt
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [Real.log_mul hn hR.ne'] at hmar
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  have hD : margin z u₀ ^ 2 * Real.log (genLoss φ z w₀) + margin z u₀ ^ 3 * ‖w₀‖
        + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z w₀
      ≤ |margin z u₀ ^ 2 * Real.log (genLoss φ z w₀) + margin z u₀ ^ 3 * ‖w₀‖
          + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z w₀| / margin z u₀ ^ 2
        * margin z u₀ ^ 2 := by
    rw [div_mul_cancel₀ _ hγ2.ne']
    exact le_abs_self _
  have hA : 0 ≤ 8 * K * η + 6 * (2 * c * (n : ℝ)) := by
    have hKη := mul_nonneg h.K_nonneg hη.le
    have hcn := mul_nonneg h.c_nonneg hn0
    linarith
  have hdiv := potential_div' hγ2 hD hpot (mul_nonneg hA hR.le)
  have habs := neg_abs_le (Real.log a)
  linarith

/-- **M3g.1 is proved.** -/
theorem m3g_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3g_1 z :=
  fun φ φ' a c K h hz hsep w₀ η hη hc h2 hK u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have htend := tendsto_genLoss_gdGenFrom h z hz hu₀ hγ hη hc h2 hK
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend (a / (n : ℝ)) (div_pos h.a_pos hnpos)
    have hsmall : ∀ t, (n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ (t + T)) < a := by
      intro t
      have h1 : dist (genLoss φ z (gdGenFrom φ' z η w₀ (t + T))) 0 < a / (n : ℝ) :=
        hT (t + T) (Nat.le_add_left T t)
      rw [Real.dist_eq, sub_zero] at h1
      have h3 := (lt_div_iff₀ hnpos).mp (lt_of_le_of_lt (le_abs_self _) h1)
      linarith
    have hC : 0 ≤ |margin z u₀ ^ 2 * Real.log (genLoss φ z w₀) + margin z u₀ ^ 3 * ‖w₀‖
          + (8 * K * η + 6 * (2 * c * (n : ℝ))) * genLoss φ z w₀| / margin z u₀ ^ 2
        + Real.log (n : ℝ) + |Real.log a| :=
      add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))
        (Real.log_natCast_nonneg n)) (abs_nonneg _)
    have hscaled : Tendsto
        (fun t => a⁻¹ * ((n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t))) atTop (𝓝 0) := by
      have hlim := (htend.const_mul (n : ℝ)).const_mul a⁻¹
      rw [mul_zero, mul_zero] at hlim
      exact hlim
    have hshift : Tendsto
        (fun t => a⁻¹ * ((n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ (t + T)))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat
        (f := fun t => a⁻¹ * ((n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t))) T).mpr hscaled
    obtain ⟨⟨T', hT'⟩, hdir⟩ := tendsto_direction_of_margin z hu₀ hγ
      (fun t => gdGenFrom φ' z η w₀ (t + T)) hC
      (fun t => mul_norm_gdGenFrom_sub_le_margin h z hz hu₀ hγ hη hc h2 hK (t + T) (hsmall t))
      (R := fun t => a⁻¹ * ((n : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ (t + T))))
      (fun t => exp_neg_norm_le_genLoss h z hz (gdGenFrom φ' z η w₀ (t + T)))
      hshift
    refine ⟨⟨T' + T, fun t ht => ?_⟩, ?_⟩
    · have e : t - T + T = t := Nat.sub_add_cancel (by omega)
      have hne : gdGenFrom φ' z η w₀ (t - T + T) ≠ 0 := hT' (t - T) (by omega)
      rwa [e] at hne
    · exact (tendsto_add_atTop_iff_nat
        (f := fun t => (‖gdGenFrom φ' z η w₀ t‖)⁻¹ • gdGenFrom φ' z η w₀ t) T).mp hdir

end ImplicitBias
