/-
# M3q proofs, part 2: the loss tends to zero for the paper's step sizes (M3q.1)

For a loss in `IsSmoothTailLoss` and `L` with `(1/n) ∑ ⟪v, z i⟫² ≤ L ‖v‖²`:

* `β ≥ 0` (a positive loss cannot satisfy the quadratic bound with `β < 0`);
* smoothness of the average: `R (w + v) ≤ R w + ⟪G w, v⟫ + (β/2) L ‖v‖²`;
* one step: `R (w - η G) ≤ R - η (1 - η β L / 2) ‖G‖²`, so `∑ ‖G_t‖² < ∞` (D1);
* with `u` separating the data, `φ'(s_j) (-⟪u, z j⟫) ≤ n ‖u‖ ‖G‖`, so `φ'(s_j(t)) → 0`, and by
  the lower bound on half-lines `s_j(t) → -∞` for every sample (D2);
* hence every `φ(s_j(t)) → 0` and the loss tends to zero.
-/
import ImplicitBias.Spec.M3q
import ImplicitBias.M3g.Basic

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

/-- No loss in the class has `β < 0`. -/
theorem IsSmoothTailLoss.beta_nonneg (h : IsSmoothTailLoss φ φ' β c a μp μm up um) :
    0 ≤ β := by
  by_contra hb
  push_neg at hb
  have hp := h.pos 0
  have hnb : 0 < -β := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * φ 0 / (-β) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) hnb.le
  have hqe : q * (-β) = 2 * φ 0 := by rw [hq]; exact div_mul_cancel₀ _ hnb.ne'
  have h1 := h.smooth 0 (q + 1)
  have h2 := h.smooth 0 (-(q + 1))
  have p1 := h.pos (0 + (q + 1))
  have p2 := h.pos (0 + -(q + 1))
  have hdd : 0 ≤ (q + 1) ^ 2 - (q + 1) := by nlinarith
  nlinarith [mul_nonneg hnb.le hdd]

/-- Smoothness of the averaged loss with the second-moment bound `L`:
`R (w + v) ≤ R w + ⟪G w, v⟫ + (β/2) L ‖v‖²`. -/
theorem genLoss_add_le_L [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2) (w v : V) :
    genLoss φ z (w + v)
      ≤ genLoss φ z w + inner ℝ (gradGenLoss φ' z w) v + β / 2 * L * ‖v‖ ^ 2 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn.le
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      φ (inner ℝ (w + v) (z i))
        ≤ φ (inner ℝ w (z i)) + inner ℝ (φ' (inner ℝ w (z i)) • z i) v
          + β / 2 * (inner ℝ v (z i)) ^ 2 := by
    intro i _
    have hs := hsm (inner ℝ w (z i)) (inner ℝ v (z i))
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v (z i)]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum hn0
  have hLv := mul_le_mul_of_nonneg_left (hL v) (by linarith : (0 : ℝ) ≤ β / 2)
  unfold genLoss gradGenLoss
  rw [real_inner_smul_left, sum_inner]
  nlinarith [hm, hLv]

/-- **One step** with the second-moment bound:
`R (w - η G w) ≤ R w - η (1 - η β L / 2) ‖G w‖²`. -/
theorem genLoss_step_le_L [NeZero n] (hβ : 0 ≤ β)
    (hsm : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    {η : ℝ} (hη : 0 < η) (w : V) :
    genLoss φ z (w - η • gradGenLoss φ' z w)
      ≤ genLoss φ z w - η * (1 - η * β * L / 2) * ‖gradGenLoss φ' z w‖ ^ 2 := by
  have e2 : ‖-(η • gradGenLoss φ' z w)‖ = η * ‖gradGenLoss φ' z w‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
  have e1 : inner ℝ (gradGenLoss φ' z w) (-(η • gradGenLoss φ' z w))
      = -(η * ‖gradGenLoss φ' z w‖ ^ 2) := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hs := genLoss_add_le_L hβ hsm z hL w (-(η • gradGenLoss φ' z w))
  rw [← sub_eq_add_neg w (η • gradGenLoss φ' z w), e1, e2] at hs
  nlinarith [hs]

/-- **(D1)** `∑ ‖G(w t)‖² < ∞` along gradient descent, for `η β L < 2`. -/
theorem summable_sq_norm_gradGen [NeZero n] (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (z : Fin n → V) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) :
    Summable (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2) := by
  have hβ := h.beta_nonneg
  have hκ : 0 < η * (1 - η * β * L / 2) := mul_pos hη (by linarith)
  have hR0 : ∀ w : V, 0 ≤ genLoss φ z w := fun w =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ => (h.pos _).le)
  have hpart : ∀ T : ℕ, ∑ t ∈ Finset.range T,
      η * (1 - η * β * L / 2) * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2
        ≤ genLoss φ z w₀ - genLoss φ z (gdGenFrom φ' z η w₀ T) := by
    intro T
    induction T with
    | zero => simp [gdGenFrom_zero]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have hs := genLoss_step_le_L hβ h.smooth z hL hη (gdGenFrom φ' z η w₀ T)
      rw [← gdGenFrom_succ] at hs
      linarith
  refine summable_of_sum_range_le (c := genLoss φ z w₀ / (η * (1 - η * β * L / 2)))
    (fun t => sq_nonneg _) (fun T => ?_)
  rw [le_div_iff₀ hκ]
  have e := (Finset.mul_sum (Finset.range T)
    (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2) (η * (1 - η * β * L / 2))).symm
  have hp := hpart T
  have hRT := hR0 (gdGenFrom φ' z η w₀ T)
  rw [e] at hp
  linarith

/-- With `u` separating the data: `φ'(s_j) (-⟪u, z j⟫) ≤ n ‖u‖ ‖G‖`. -/
theorem deriv_mul_le_norm_grad [NeZero n] (hpos : ∀ s, 0 < φ' s) (z : Fin n → V) (u : V)
    (hu : ∀ i, inner ℝ u (z i) < 0) (w : V) (j : Fin n) :
    φ' (inner ℝ w (z j)) * (-inner ℝ u (z j))
      ≤ (n : ℝ) * (‖u‖ * ‖gradGenLoss φ' z w‖) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hI : inner ℝ u (gradGenLoss φ' z w)
      = (n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i) := by
    unfold gradGenLoss
    rw [real_inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right]
  have hsingle : φ' (inner ℝ w (z j)) * (-inner ℝ u (z j))
      ≤ ∑ i, φ' (inner ℝ w (z i)) * (-inner ℝ u (z i)) :=
    Finset.single_le_sum (f := fun i => φ' (inner ℝ w (z i)) * (-inner ℝ u (z i)))
      (fun i _ => mul_nonneg (hpos _).le (by linarith [hu i])) (Finset.mem_univ j)
  have hneg : ∑ i, φ' (inner ℝ w (z i)) * (-inner ℝ u (z i))
      = -(∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcs : -inner ℝ u (gradGenLoss φ' z w) ≤ ‖u‖ * ‖gradGenLoss φ' z w‖ :=
    le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
  rw [hI] at hcs
  have h2 := mul_le_mul_of_nonneg_left hcs hn.le
  have e : (n : ℝ) * -((n : ℝ)⁻¹ * ∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i))
      = -(∑ i, φ' (inner ℝ w (z i)) * inner ℝ u (z i)) := by
    rw [mul_neg, mul_inv_cancel_left₀ hn.ne']
  linarith [hsingle, hneg, h2, e]

/-- **(D2)** Every sample goes to the tail: `⟪w t, z j⟫ → -∞`. -/
theorem tendsto_inner_gdGen_atBot [NeZero n] (h : IsSmoothTailLoss φ φ' β c a μp μm up um)
    (z : Fin n → V) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) (j : Fin n) :
    Tendsto (fun t => inner ℝ (gdGenFrom φ' z η w₀ t) (z j)) atTop atBot := by
  have hG2 := (summable_sq_norm_gradGen h z hL w₀ hη hηβ).tendsto_atTop_zero
  have hG : Tendsto (fun t => ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hG2
    have e : ∀ t : ℕ, Real.sqrt (‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ ^ 2)
        = ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖ := fun t => Real.sqrt_sq (norm_nonneg _)
    simp only [Function.comp_def, e, Real.sqrt_zero] at hc
    exact hc
  obtain ⟨u, hu⟩ := hsep
  have hc : 0 < -inner ℝ u (z j) := by linarith [hu j]
  have hlim : Tendsto (fun t => (n : ℝ) * ‖u‖ / (-inner ℝ u (z j))
      * ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)‖) atTop (𝓝 0) := by
    simpa using hG.const_mul ((n : ℝ) * ‖u‖ / (-inner ℝ u (z j)))
  have hφ' : Tendsto (fun t => φ' (inner ℝ (gdGenFrom φ' z η w₀ t) (z j))) atTop (𝓝 0) := by
    refine squeeze_zero (fun t => (h.deriv_pos _).le) (fun t => ?_) hlim
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hb := deriv_mul_le_norm_grad h.deriv_pos z u hu (gdGenFrom φ' z η w₀ t) j
    nlinarith [hb]
  rw [tendsto_atBot]
  intro S
  obtain ⟨m, hm, hmS⟩ := h.deriv_lower S
  filter_upwards [hφ'.eventually (gt_mem_nhds hm)] with t ht
  by_contra hlt
  push_neg at hlt
  exact absurd (hmS _ hlt.le) (not_le.mpr ht)

/-- **M3q.1.** For a loss in the class, on separable data, from any `w₀`, with
`η β L < 2`: the loss tends to zero along gradient descent. -/
theorem m3q_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3q_1 z := by
  unfold M3q_1
  intro φ φ' β c a μp μm up um h hsep L hL w₀ η hη hηβ
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hφ : ∀ j : Fin n,
      Tendsto (fun t => φ (inner ℝ (gdGenFrom φ' z η w₀ t) (z j))) atTop (𝓝 0) :=
    fun j => h.tendsto_zero.comp (tendsto_inner_gdGen_atBot h z hsep hL w₀ hη hηβ j)
  rw [tendsto_order]
  refine ⟨fun b hb => Filter.Eventually.of_forall fun t => lt_of_lt_of_le hb ?_, fun b hb => ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr hn.le) (Finset.sum_nonneg fun i _ => (h.pos _).le)
  · have hev : ∀ᶠ t in atTop, ∀ j : Fin n, φ (inner ℝ (gdGenFrom φ' z η w₀ t) (z j)) < b :=
      Filter.eventually_all.2 fun j => (hφ j).eventually (gt_mem_nhds hb)
    filter_upwards [hev] with t ht
    unfold genLoss
    have hlt : ∑ j, φ (inner ℝ (gdGenFrom φ' z η w₀ t) (z j)) < ∑ _j : Fin n, b :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => ht j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    calc (n : ℝ)⁻¹ * ∑ j, φ (inner ℝ (gdGenFrom φ' z η w₀ t) (z j))
        < (n : ℝ)⁻¹ * ((n : ℝ) * b) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hn)
      _ = b := inv_mul_cancel_left₀ hn.ne' b

end ImplicitBias
