/-
# M3p proofs, part 3: the part orthogonal to the positive samples grows at most like `log log t`

Step 4 of `docs/proof-M3p.md`, for an abstract sequence `w` with `w (t+1) = w t - η G(w t)`
that is split as `w t = P t + q t`, `P t` in the span of the samples with positive weight and
`q t` orthogonal to them. With `r = q - 2 log (log t) v` the squared norm satisfies the
recurrence of `sq_step_bound`.

`maxHeartbeats` is raised to 400000 for the main lemma `exists_orth_loglog` only (one long
proof with several `linarith` calls).
-/
import ImplicitBias.M3p.Series
import ImplicitBias.M3p.Cert
import ImplicitBias.M3n.Remainder

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

theorem inner_eq_zero_of_mem_posSpan (z : Fin n → V) {α : Fin n → ℝ} {v : V}
    (hv : ∀ i, 0 < α i → inner ℝ v (z i) = 0) {x : V} (hx : x ∈ posSpan z α) :
    inner ℝ v x = 0 := by
  unfold posSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hv i hi
  | zero => exact inner_zero_right v
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- The contribution of a degenerate support vector. -/
theorem deg_real {B₁ t L y x f : ℝ} (hB : 0 ≤ B₁) (ht : 0 < t) (hL : 0 < L) (hy : 0 < y)
    (hx : x ≤ -y - 2 * Real.log L) (hf : f ≤ B₁ / t * Real.exp x) :
    f * y ≤ B₁ / (t * L ^ 2) := by
  have hE : Real.exp (-y - 2 * Real.log L) * (Real.exp y * L ^ 2) = 1 := by
    have e1 : L ^ 2 = Real.exp (2 * Real.log L) := by
      rw [two_mul, Real.exp_add, Real.exp_log hL, pow_two]
    have e2 : -y - 2 * Real.log L + (y + 2 * Real.log L) = 0 := by ring
    rw [e1, ← Real.exp_add, ← Real.exp_add, e2, Real.exp_zero]
  have h1 : f * t ≤ B₁ * Real.exp x := by
    have h := mul_le_mul_of_nonneg_right hf ht.le
    rwa [mul_right_comm, div_mul_cancel₀ _ ht.ne'] at h
  have h2 : Real.exp x ≤ Real.exp (-y - 2 * Real.log L) := Real.exp_le_exp.mpr hx
  have h3 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hyL : 0 ≤ y * L ^ 2 := mul_nonneg hy.le (sq_nonneg L)
  rw [le_div_iff₀ (mul_pos ht (pow_pos hL 2))]
  calc f * y * (t * L ^ 2) = f * t * (y * L ^ 2) := by ring
    _ ≤ B₁ * Real.exp x * (y * L ^ 2) := mul_le_mul_of_nonneg_right h1 hyL
    _ ≤ B₁ * Real.exp (-y - 2 * Real.log L) * (Real.exp y * L ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hB)
          (mul_le_mul_of_nonneg_right h3 (sq_nonneg L)) hyL
          (mul_nonneg hB (Real.exp_pos _).le)
    _ = B₁ := by rw [mul_assoc, hE, mul_one]

/-- `-⟪r, G w⟫ ≤ g + e ‖r‖` when `r` is orthogonal to the positive samples, `e` bounds `φ'`
on the samples that are not support vectors, and `g` bounds the contribution of each
degenerate support vector. -/
theorem neg_inner_gradGen_le (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {φ' : ℝ → ℝ}
    (hφ : ∀ s, 0 < φ' s) {u₀ : V} {α : Fin n → ℝ} {r w : V} {e g : ℝ} (he : 0 ≤ e)
    (hg : 0 ≤ g) (hr : ∀ i, 0 < α i → inner ℝ r (z i) = 0)
    (hns : ∀ i, ¬ IsSupportVector z u₀ i → φ' (inner ℝ w (z i)) ≤ e)
    (hdeg : ∀ i, IsSupportVector z u₀ i → ¬ 0 < α i → 0 < -inner ℝ r (z i) →
      φ' (inner ℝ w (z i)) * (-inner ℝ r (z i)) ≤ g) :
    -inner ℝ r (gradGenLoss φ' z w) ≤ g + e * ‖r‖ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [inner_gradGenLoss_right, ← mul_neg, ← Finset.sum_neg_distrib]
  have her : 0 ≤ e * ‖r‖ := mul_nonneg he (norm_nonneg r)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      -(φ' (inner ℝ w (z i)) * inner ℝ r (z i)) ≤ g + e * ‖r‖ := by
    intro i _
    by_cases hpos : 0 < α i
    · rw [hr i hpos, mul_zero, neg_zero]
      linarith
    · by_cases hi : IsSupportVector z u₀ i
      · by_cases hy : 0 < -inner ℝ r (z i)
        · have h1 := hdeg i hi hpos hy
          linarith
        · have h1 : 0 ≤ φ' (inner ℝ w (z i)) * inner ℝ r (z i) :=
            mul_nonneg (hφ _).le (by linarith)
          linarith
      · have h1 := abs_real_inner_le_norm r (z i)
        have h2 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg r)
        have h3 : |inner ℝ r (z i)| ≤ ‖r‖ := by linarith
        have h4 : -|inner ℝ r (z i)| ≤ inner ℝ r (z i) := (abs_le.mp (le_refl _)).1
        have h5 := mul_le_mul (hns i hi) h3 (abs_nonneg _) he
        have h6 := mul_le_mul_of_nonneg_left h4 (hφ (inner ℝ w (z i))).le
        linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne'] at hm
  exact hm

/-- `|⟪x, G w⟫| ≤ e ‖x‖` when `φ' ⟪w, z i⟫ ≤ e` for every sample. -/
theorem abs_inner_gradGen_le_all (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {φ' : ℝ → ℝ}
    (hφ : ∀ s, 0 < φ' s) {x w : V} {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ i, φ' (inner ℝ w (z i)) ≤ e) :
    |inner ℝ x (gradGenLoss φ' z w)| ≤ e * ‖x‖ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [inner_gradGenLoss_right, abs_mul, abs_of_pos (inv_pos.mpr hn)]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |φ' (inner ℝ w (z i)) * inner ℝ x (z i)| ≤ e * ‖x‖ := by
    intro i _
    rw [abs_mul, abs_of_pos (hφ _)]
    have h1 := abs_real_inner_le_norm x (z i)
    have h2 := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg x)
    have h3 : |inner ℝ x (z i)| ≤ ‖x‖ := by linarith
    exact mul_le_mul (he i) h3 (abs_nonneg _) he0
  have hs := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le
  rw [inv_mul_cancel_left₀ hn.ne'] at hm
  exact hm

/-- One step of the potential. -/
theorem norm_add_sq_step {r dq v : V} {η g e E δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : inner ℝ r dq ≤ η * (g + e * ‖r‖)) (h2 : ‖dq‖ ≤ η * E) :
    ‖r + (dq - (2 * δ) • v)‖ ^ 2
      ≤ ‖r‖ ^ 2 + (2 * η * g + (η * E + 2 * δ * ‖v‖) ^ 2)
        + (2 * η * e + 4 * δ * ‖v‖) * ‖r‖ := by
  rw [norm_add_sq_real, inner_sub_right, real_inner_smul_right]
  have h3 := abs_real_inner_le_norm r v
  have h4 : -inner ℝ r v ≤ ‖r‖ * ‖v‖ := by
    have h := (abs_le.mp (le_refl |inner ℝ r v|)).1
    linarith
  have h2δ : (0 : ℝ) ≤ 2 * δ := by linarith
  have h5 : ‖dq - (2 * δ) • v‖ ≤ η * E + 2 * δ * ‖v‖ := by
    have h := norm_sub_le dq ((2 * δ) • v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h2δ] at h
    linarith
  have h6 : ‖dq - (2 * δ) • v‖ ^ 2 ≤ (η * E + 2 * δ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h5 2
  have h7 := mul_le_mul_of_nonneg_left h4 h2δ
  nlinarith [h1, h6, h7]

set_option maxHeartbeats 400000 in
/-- **The part orthogonal to the positive samples is `O(log log t)`.** -/
theorem exists_orth_loglog (z : Fin n → V) (hz : ∀ i, ‖z i‖ ≤ 1) {φ' : ℝ → ℝ}
    (hφ : ∀ s, 0 < φ' s) {u₀ : V} {α : Fin n → ℝ} {v : V} (hα : ∀ i, 0 ≤ α i)
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0)
    (hvd : ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1)
    {η : ℝ} (hη : 0 < η) (w P q : ℕ → V)
    (hstep : ∀ t, w (t + 1) = w t - η • gradGenLoss φ' z (w t))
    (hP : ∀ t, P t ∈ posSpan z α) (hq : ∀ t i, 0 < α i → inner ℝ (q t) (z i) = 0)
    (hw : ∀ t, w t = P t + q t) (T : ℕ) (hT : 3 ≤ T) {E Kd ε B₁ : ℝ} (hE0 : 0 ≤ E)
    (hKd : 0 ≤ Kd) (hε : 0 < ε) (hB₁ : 0 ≤ B₁)
    (hE : ∀ k i, φ' (inner ℝ (w (T + k)) (z i)) ≤ E * (((T + k : ℕ) : ℝ))⁻¹)
    (hK : ∀ k i, ¬ IsSupportVector z u₀ i →
      φ' (inner ℝ (w (T + k)) (z i)) ≤ Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹)
    (hD : ∀ k i, IsSupportVector z u₀ i → α i = 0 →
      φ' (inner ℝ (w (T + k)) (z i))
        ≤ B₁ / ((T + k : ℕ) : ℝ) * Real.exp (inner ℝ (q (T + k)) (z i))) :
    ∃ C : ℝ, ∀ k : ℕ,
      ‖q (T + k)‖ ≤ C + 6 * ‖v‖ * Real.log (Real.log ((T + k : ℕ) : ℝ)) := by
  obtain ⟨lg, hlg⟩ : ∃ lg : ℕ → ℝ,
      lg = fun k => Real.log (Real.log ((T + k : ℕ) : ℝ)) := ⟨_, rfl⟩
  have hlgk : ∀ k, lg k = Real.log (Real.log ((T + k : ℕ) : ℝ)) := fun k => congrFun hlg k
  obtain ⟨r, hr⟩ : ∃ r : ℕ → V, r = fun k => q (T + k) - (2 * lg k) • v := ⟨_, rfl⟩
  have hrk : ∀ k, r k = q (T + k) - (2 * lg k) • v := fun k => congrFun hr k
  have ht3 : ∀ k, (3 : ℝ) ≤ ((T + k : ℕ) : ℝ) := fun k => by
    exact_mod_cast le_trans hT (Nat.le_add_right T k)
  have ht0 : ∀ k, (0 : ℝ) < ((T + k : ℕ) : ℝ) := fun k => by linarith [ht3 k]
  have hlog1 : ∀ k, 1 < Real.log ((T + k : ℕ) : ℝ) := fun k => one_lt_log_of_three_le (ht3 k)
  have hlg0 : ∀ k, 0 ≤ lg k := fun k => by
    rw [hlgk]
    exact Real.log_nonneg (hlog1 k).le
  have hδ : ∀ k, 0 ≤ lg (k + 1) - lg k ∧ lg (k + 1) - lg k ≤ 1 / ((T + k : ℕ) : ℝ) := by
    intro k
    have h := loglog_succ_sub_le (ht3 k)
    have e : ((T + (k + 1) : ℕ) : ℝ) = ((T + k : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hlgk (k + 1), hlgk k, e]
    exact h
  have hro : ∀ k i, 0 < α i → inner ℝ (r k) (z i) = 0 := by
    intro k i hi
    rw [hrk, inner_sub_left, real_inner_smul_left, hq _ i hi, hvo i hi, mul_zero, sub_zero]
  -- the change of `q` against a vector orthogonal to the positive samples
  have hdq : ∀ k x, (∀ i, 0 < α i → inner ℝ x (z i) = 0) →
      inner ℝ x (q (T + k + 1) - q (T + k))
        = -(η * inner ℝ x (gradGenLoss φ' z (w (T + k)))) := by
    intro k x hx
    have h1 := hstep (T + k)
    have ha := hw (T + k + 1)
    have hb := hw (T + k)
    have hq1 : q (T + k + 1) = w (T + k + 1) - P (T + k + 1) := by
      rw [ha]
      abel
    have hq0 : q (T + k) = w (T + k) - P (T + k) := by
      rw [hb]
      abel
    have e1 : q (T + k + 1) - q (T + k)
        = -(η • gradGenLoss φ' z (w (T + k))) - (P (T + k + 1) - P (T + k)) := by
      rw [hq1, hq0, h1]
      abel
    have hPz := inner_eq_zero_of_mem_posSpan z hx (Submodule.sub_mem _ (hP (T + k + 1)) (hP (T + k)))
    rw [e1, inner_sub_right, inner_neg_right, real_inner_smul_right, hPz, sub_zero]
  -- the sequences of `sq_step_bound`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = η * E + 2 * ‖v‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    have h1 := mul_nonneg hη.le hE0
    have h2 := norm_nonneg v
    linarith
  obtain ⟨sa, hsa⟩ : ∃ sa : ℕ → ℝ, sa = fun k =>
      2 * η * B₁ * (1 / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2))
        + A ^ 2 * ((((T + k : ℕ) : ℝ)) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hsak : ∀ k, sa k
      = 2 * η * B₁ * (1 / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2))
        + A ^ 2 * ((((T + k : ℕ) : ℝ)) ^ 2)⁻¹ := fun k => congrFun hsa k
  obtain ⟨sb, hsb⟩ : ∃ sb : ℕ → ℝ, sb = fun k =>
      2 * η * Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ + 4 * ‖v‖ * (lg (k + 1) - lg k) :=
    ⟨_, rfl⟩
  have hsbk : ∀ k, sb k
      = 2 * η * Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ + 4 * ‖v‖ * (lg (k + 1) - lg k) :=
    fun k => congrFun hsb k
  have hf1 : ∀ k, 0 ≤ 1 / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2) := fun k =>
    div_nonneg zero_le_one (mul_nonneg (ht0 k).le (sq_nonneg _))
  have hf2 : ∀ k, 0 ≤ ((((T + k : ℕ) : ℝ)) ^ 2)⁻¹ := fun k => inv_nonneg.mpr (sq_nonneg _)
  have hf3 : ∀ k, 0 ≤ ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ := fun k =>
    inv_nonneg.mpr (Real.rpow_nonneg (ht0 k).le _)
  have hηB : 0 ≤ 2 * η * B₁ := mul_nonneg (by linarith) hB₁
  have hηK : 0 ≤ 2 * η * Kd := mul_nonneg (by linarith) hKd
  have h4v : 0 ≤ 4 * ‖v‖ := by
    have h2 := norm_nonneg v
    linarith
  have hsa0 : ∀ k, 0 ≤ sa k := fun k => by
    rw [hsak]
    exact add_nonneg (mul_nonneg hηB (hf1 k)) (mul_nonneg (sq_nonneg A) (hf2 k))
  have hsb0 : ∀ k, 0 ≤ sb k := fun k => by
    rw [hsbk]
    exact add_nonneg (mul_nonneg hηK (hf3 k)) (mul_nonneg h4v (hδ k).1)
  -- the recurrence
  have hrec : ∀ k, ‖r (k + 1)‖ ^ 2 ≤ ‖r k‖ ^ 2 + sa k + sb k * ‖r k‖ := by
    intro k
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = lg (k + 1) - lg k := ⟨_, rfl⟩
    obtain ⟨hδ0, hδ1⟩ := hδ k
    rw [← hδdef] at hδ0 hδ1
    obtain ⟨dq, hdqdef⟩ : ∃ dq : V, dq = q (T + k + 1) - q (T + k) := ⟨_, rfl⟩
    have halg : r (k + 1) = r k + (dq - (2 * δ) • v) := by
      have e1 : r (k + 1) = q (T + k + 1) - (2 * lg (k + 1)) • v := hrk (k + 1)
      rw [e1, hrk k, hdqdef, hδdef, mul_sub, sub_smul]
      abel
    have hdqo : ∀ i, 0 < α i → inner ℝ dq (z i) = 0 := by
      intro i hi
      rw [hdqdef, inner_sub_left, hq _ i hi, hq _ i hi, sub_zero]
    have he0 : 0 ≤ Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ := mul_nonneg hKd (hf3 k)
    have hg0 : 0 ≤ B₁ / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2) :=
      div_nonneg hB₁ (mul_nonneg (ht0 k).le (sq_nonneg _))
    have hB := neg_inner_gradGen_le z hz hφ (u₀ := u₀) (α := α) (r := r k) (w := w (T + k))
      he0 hg0 (hro k) (hK k)
      (fun i hi hnpos hy => by
        have hα0 : α i = 0 := le_antisymm (not_lt.mp hnpos) (hα i)
        have e1 : inner ℝ (r k) (z i)
            = inner ℝ (q (T + k)) (z i) - 2 * lg k * inner ℝ v (z i) := by
          rw [hrk, inner_sub_left, real_inner_smul_left]
        have h2 := mul_le_mul_of_nonneg_left (hvd i hi hα0)
          (by linarith [hlg0 k] : (0 : ℝ) ≤ 2 * lg k)
        have hx : inner ℝ (q (T + k)) (z i)
            ≤ -(-inner ℝ (r k) (z i)) - 2 * Real.log (Real.log ((T + k : ℕ) : ℝ)) := by
          rw [← hlgk k]
          linarith
        exact deg_real hB₁ (ht0 k) (by linarith [hlog1 k]) hy hx (hD k i hi hα0))
    have h1 : inner ℝ (r k) dq
        ≤ η * (B₁ / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2)
          + Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ * ‖r k‖) := by
      rw [hdqdef, hdq k (r k) (hro k)]
      have hm := mul_le_mul_of_nonneg_left hB hη.le
      linarith
    have hE1 : 0 ≤ E * (((T + k : ℕ) : ℝ))⁻¹ := mul_nonneg hE0 (inv_nonneg.mpr (ht0 k).le)
    have h2 : ‖dq‖ ≤ η * (E * (((T + k : ℕ) : ℝ))⁻¹) := by
      have hself : inner ℝ dq dq = -(η * inner ℝ dq (gradGenLoss φ' z (w (T + k)))) := by
        have h := hdq k dq hdqo
        rw [← hdqdef] at h
        exact h
      rw [real_inner_self_eq_norm_sq] at hself
      have habs := abs_inner_gradGen_le_all z hz hφ (x := dq) (w := w (T + k)) hE1 (hE k)
      have hlow := (abs_le.mp habs).1
      have hm := mul_le_mul_of_nonneg_left hlow hη.le
      have hηe : 0 ≤ η * (E * (((T + k : ℕ) : ℝ))⁻¹) := mul_nonneg hη.le hE1
      by_contra hlt
      have hlt' : η * (E * (((T + k : ℕ) : ℝ))⁻¹) < ‖dq‖ := not_le.mp hlt
      have hpos : 0 < ‖dq‖ := lt_of_le_of_lt hηe hlt'
      have hp := mul_pos (sub_pos.mpr hlt') hpos
      nlinarith [hself, hm, hp]
    have hstepk := norm_add_sq_step (v := v) hδ0 h1 h2
    have hsq : (η * (E * (((T + k : ℕ) : ℝ))⁻¹) + 2 * δ * ‖v‖) ^ 2
        ≤ A ^ 2 * ((((T + k : ℕ) : ℝ)) ^ 2)⁻¹ := by
      have hv0 := norm_nonneg v
      have hd' : δ ≤ (((T + k : ℕ) : ℝ))⁻¹ := by
        rw [one_div] at hδ1
        exact hδ1
      have hle : η * (E * (((T + k : ℕ) : ℝ))⁻¹) + 2 * δ * ‖v‖ ≤ A * (((T + k : ℕ) : ℝ))⁻¹ := by
        rw [hA]
        have hm := mul_le_mul_of_nonneg_right hd' (by linarith : (0 : ℝ) ≤ 2 * ‖v‖)
        linarith
      have h0 : 0 ≤ η * (E * (((T + k : ℕ) : ℝ))⁻¹) + 2 * δ * ‖v‖ := by
        have hm := mul_nonneg (mul_nonneg zero_le_two hδ0) hv0
        have hm2 := mul_nonneg hη.le hE1
        linarith
      have hp := pow_le_pow_left₀ h0 hle 2
      rw [mul_pow, inv_pow] at hp
      exact hp
    rw [halg, hsak k, hsbk k, ← hδdef]
    refine le_trans hstepk ?_
    have hrn := norm_nonneg (r k)
    have e2 : 2 * η * B₁ * (1 / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2))
        = 2 * η * (B₁ / (((T + k : ℕ) : ℝ) * Real.log ((T + k : ℕ) : ℝ) ^ 2)) := by
      ring
    rw [e2]
    have e3 : (2 * η * (Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹) + 4 * δ * ‖v‖) * ‖r k‖
        = (2 * η * Kd * ((((T + k : ℕ) : ℝ)) ^ (1 + ε))⁻¹ + 4 * ‖v‖ * δ) * ‖r k‖ := by
      ring
    rw [e3]
    linarith
  -- apply the comparison lemma
  have hcmp : ∀ k, ‖r k‖ ≤ 1 + ‖r 0‖ + ∑ j ∈ Finset.range k, (sa j + sb j) := by
    intro k
    have h := sq_step_bound (fun k => ‖r k‖) sa sb 0 (fun t => norm_nonneg (r t)) hsa0 hsb0
      (fun j => by
        simp only [zero_add]
        exact hrec j) k
    simp only [zero_add] at h
    exact h
  -- the sums
  have hs2 : Summable (fun j : ℕ => ((((T + j : ℕ) : ℝ)) ^ 2)⁻¹) := by
    have h0 : Summable (fun j : ℕ => (((j : ℕ) : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have h1 := (summable_nat_add_iff T).mpr h0
    have e : (fun j : ℕ => ((((T + j : ℕ) : ℝ)) ^ 2)⁻¹)
        = fun j : ℕ => ((((j + T : ℕ) : ℝ)) ^ 2)⁻¹ := funext fun j => by rw [add_comm]
    rw [e]
    exact h1
  have hs3 : Summable (fun j : ℕ => ((((T + j : ℕ) : ℝ)) ^ (1 + ε))⁻¹) := by
    have h0 : Summable (fun j : ℕ => (((j : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have h1 := (summable_nat_add_iff T).mpr h0
    have e : (fun j : ℕ => ((((T + j : ℕ) : ℝ)) ^ (1 + ε))⁻¹)
        = fun j : ℕ => ((((j + T : ℕ) : ℝ)) ^ (1 + ε))⁻¹ := funext fun j => by rw [add_comm]
    rw [e]
    exact h1
  refine ⟨1 + ‖r 0‖ + 2 * η * B₁ * (1 / Real.log ((T : ℝ) - 1))
      + A ^ 2 * (∑' j : ℕ, ((((T + j : ℕ) : ℝ)) ^ 2)⁻¹)
      + 2 * η * Kd * (∑' j : ℕ, ((((T + j : ℕ) : ℝ)) ^ (1 + ε))⁻¹), fun k => ?_⟩
  have h1 := hcmp k
  have hsum : ∑ j ∈ Finset.range k, (sa j + sb j)
      = 2 * η * B₁ * (∑ j ∈ Finset.range k,
            1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2))
        + A ^ 2 * (∑ j ∈ Finset.range k, ((((T + j : ℕ) : ℝ)) ^ 2)⁻¹)
        + 2 * η * Kd * (∑ j ∈ Finset.range k, ((((T + j : ℕ) : ℝ)) ^ (1 + ε))⁻¹)
        + 4 * ‖v‖ * (∑ j ∈ Finset.range k, (lg (j + 1) - lg j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsak j, hsbk j]
    ring
  rw [hsum, Finset.sum_range_sub] at h1
  have hp1 := mul_le_mul_of_nonneg_left (sum_inv_mul_log_sq_le' T hT k) hηB
  have hp2 := mul_le_mul_of_nonneg_left
    (hs2.sum_le_tsum (Finset.range k) (fun j _ => hf2 j)) (sq_nonneg A)
  have hp3 := mul_le_mul_of_nonneg_left
    (hs3.sum_le_tsum (Finset.range k) (fun j _ => hf3 j)) hηK
  have hl0 := mul_nonneg h4v (hlg0 0)
  have hqk : q (T + k) = r k + (2 * lg k) • v := by
    rw [hrk k]
    abel
  have hn := norm_add_le (r k) ((2 * lg k) • v)
  rw [← hqk, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [hlg0 k] : (0 : ℝ) ≤ 2 * lg k)] at hn
  rw [← hlgk k]
  linarith

end ImplicitBias
