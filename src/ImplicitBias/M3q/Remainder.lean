/-
# M3q proofs, part 8: the remainder grows at most like `log log t` (Step B, assembled)

Setting of M3q.1, with a dual certificate `α` and a direction `v` as in M3p
(`⟪v, z i⟫ = 0` where `α i > 0`, `⟪v, z i⟫ ≤ -1` on support vectors with `α i = 0`).
With the shift `w̃` (`exists_shift`, weight `A = a γ η c / n`) and

    r t = w t - (log t / (a γ)) u₀ - w̃ - (2 log log t / a) v,

for `t ≥ T` (every `⟪w t, z i⟫` below `-tailDepth`, by M3q.1's D2):

    ‖r (t+1)‖² ≤ ‖r t‖² + a_t + b_t ‖r t‖,
    a_t = 2 (η/n) (∑ B) Fb θ t + 3 η² ‖G (w t)‖² + c₃ / t²,
    b_t = 2 / (a γ t²) + (4 ‖v‖ / a) (log log (t+1) - log log t).

`∑ a_t` is bounded (D1, `∑ t^{-(1+θ)}`, `∑ 1/(t log² t)`, `∑ 1/t²`) and `∑ b_t` telescopes,
so `‖r t‖ ≤ C₀ + (4 ‖v‖ / a) log log t` by `sq_step_bound`. Undoing the decomposition gives
`‖(a γ) w t - log t u₀‖ ≤ C + 6 γ ‖v‖ log log t`.
-/
import ImplicitBias.M3q.Consts

set_option maxHeartbeats 400000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {β c a μp μm up um : ℝ}

theorem rpow_inv_eq_exp {m θ : ℝ} (hm : 0 < m) :
    Real.exp (-((1 + θ) * Real.log m)) = (m ^ (1 + θ))⁻¹ := by
  rw [Real.rpow_def_of_pos hm, ← Real.exp_neg, mul_comm]

theorem sq_add3_le (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - w), sq_nonneg (x - w)]

/-- **Step B.** -/
theorem exists_rem_bound [FiniteDimensional ℝ V] (z : Fin n → V)
    (h : IsSmoothTailLoss φ φ' β c a μp μm up um) (hsep : Separable z) {L : ℝ}
    (hL : ∀ v : V, (n : ℝ)⁻¹ * ∑ i, (inner ℝ v (z i)) ^ 2 ≤ L * ‖v‖ ^ 2)
    (w₀ : V) {η : ℝ} (hη : 0 < η) (hηβ : η * β * L < 2) {u₀ : V} (hu₀ : IsMaxMarginDir z u₀)
    {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {v : V}
    (hvo : ∀ i, 0 < α i → inner ℝ v (z i) = 0)
    (hvd : ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) :
    ∃ (T : ℕ) (C : ℝ), 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        ≤ C + 6 * margin z u₀ * ‖v‖ * Real.log (Real.log (t : ℝ)) := by
  obtain ⟨hc, ha, hμp, hμm, _, _, _, _⟩ := h.tail
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  set γ := margin z u₀ with hγdef
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have haγ : 0 < a * γ := mul_pos ha hγ
  have hA : 0 < a * γ * η * c / n := by positivity
  obtain ⟨wt, hwt⟩ := exists_shift z hα hA ha
  obtain ⟨δ, hδ, hgap⟩ := exists_gap z u₀
  set θ := min (μp / a) (min (2 * μm / a) (δ / (2 * γ))) with hθdef
  have hθ : 0 < θ := lt_min (div_pos hμp ha) (lt_min (by positivity) (by positivity))
  have hθp : θ ≤ μp / a := min_le_left _ _
  have hθm : θ ≤ 2 * μm / a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθd : θ ≤ δ / (2 * γ) := le_trans (min_le_right _ _) (min_le_right _ _)
  choose B hB0 hB using fun i => exists_eTerm_le z (wt := wt) (v := v) ha hc hγ hγdef hδ
    hgap hθp hθm hθd hα hsl hvo hvd i
  -- deep in the tail from some step on (D2)
  have hev : ∀ᶠ t in atTop, ∀ i, inner ℝ (gdGenFrom φ' z η w₀ t) (z i) ≤ -tailDepth μm up um :=
    Filter.eventually_all.mpr fun i =>
      (tendsto_inner_gdGen_atBot h z hsep hL w₀ hη hηβ i).eventually (eventually_le_atBot _)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = max T₀ 3 := ⟨_, rfl⟩
  have hT3 : 3 ≤ T := by rw [hTdef]; exact le_max_right _ _
  have hTT₀ : T₀ ≤ T := by rw [hTdef]; exact le_max_left _ _
  -- the decomposition
  set W : ℕ → V := fun t => gdGenFrom φ' z η w₀ t with hWdef
  set G : ℕ → V := fun t => gradGenLoss φ' z (W t) with hGdef
  set lg : ℕ → ℝ := fun t => Real.log (Real.log (t : ℝ)) with hlgdef
  set p : ℕ → ℝ := fun t => Real.log (t : ℝ) / (a * γ) with hpdef
  set q : ℕ → ℝ := fun t => 2 * lg t / a with hqdef
  set r : ℕ → V := fun t => W t - p t • u₀ - wt - q t • v with hrdef
  have hWr : ∀ t, W t = r t + p t • u₀ + wt + q t • v := fun t => by
    simp only [hrdef]; abel
  have hWstep : ∀ t, W (t + 1) = W t - η • G t := fun t => rfl
  have ht3 : ∀ t : ℕ, T ≤ t → (3 : ℝ) ≤ (t : ℝ) := fun t ht => by
    exact_mod_cast le_trans hT3 ht
  have hlg0 : ∀ t : ℕ, T ≤ t → 0 ≤ lg t := fun t ht =>
    Real.log_nonneg (one_lt_log_of_three_le (ht3 t ht)).le
  -- the per-step constants
  set SB := ∑ i, B i with hSB
  have hSB0 : 0 ≤ SB := Finset.sum_nonneg fun i _ => hB0 i
  set c₃ := 3 / (a * γ) ^ 2 + 12 * ‖v‖ ^ 2 / a ^ 2 with hc₃
  have hc₃0 : 0 ≤ c₃ := by positivity
  set aS : ℕ → ℝ := fun t => 2 * (η / n) * SB * Fb θ (t : ℝ) + 3 * (η ^ 2 * ‖G t‖ ^ 2)
    + c₃ * (1 / (t : ℝ) ^ 2) with haSdef
  set bS : ℕ → ℝ := fun t => 2 / (a * γ) * (1 / (t : ℝ) ^ 2) + 4 * ‖v‖ / a * (lg (t + 1) - lg t)
    with hbSdef
  -- one step
  have hstep : ∀ t : ℕ, T ≤ t → ‖r (t + 1)‖ ^ 2 ≤ ‖r t‖ ^ 2 + aS t + bS t * ‖r t‖ := by
    intro t ht
    have h3 := ht3 t ht
    have ht0 : (0 : ℝ) < (t : ℝ) := by linarith
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    set Δ : V := -(η • G t) - (p (t + 1) - p t) • u₀ - (q (t + 1) - q t) • v with hΔ
    have er : r (t + 1) = r t + Δ := by
      simp only [hrdef, hΔ, hWstep, sub_smul]
      abel
    -- the logarithmic increments
    obtain ⟨hd0, hd1⟩ := inv_sub_dlog ht0
    have hdl := dlog_le ht0
    obtain ⟨hg0, hg1⟩ := loglog_succ_sub_le h3
    have hlgs : lg (t + 1) - lg t
        = Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ)) := by
      simp only [hlgdef, hcast]
    have hps : p (t + 1) - p t = (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) / (a * γ) := by
      simp only [hpdef, hcast]; ring
    have hqs : q (t + 1) - q t = 2 * (lg (t + 1) - lg t) / a := by
      simp only [hqdef]; ring
    -- the main term
    have hid := inner_identity z φ' (r := r t) (w := W t) (t := (t : ℝ)) hrep hwt rfl ha.ne'
      hγ.ne' ht0.ne'
    have hterm : ∀ i, (φ' (inner ℝ (W t) (z i))
          - posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i))))
          * (-inner ℝ (r t) (z i)) ≤ B i * Fb θ (t : ℝ) := by
      intro i
      have hs : inner ℝ (W t) (z i)
          = sig z u₀ wt v a γ i (t : ℝ) - (-inner ℝ (r t) (z i)) := by
        rw [hWr t]
        simp only [sig, inner_add_left, real_inner_smul_left, hpdef, hqdef, hlgdef]
        ring
      have hK : posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i)))
          = posInd α i * (c * Real.exp (a * sig z u₀ wt v a γ i (t : ℝ))) := by
        rcases posInd_cases α i with h0 | h1
        · rw [h0, zero_mul, zero_mul]
        · have hpos := posInd_eq_one.mp h1
          have hsv : inner ℝ u₀ (z i) = -γ := by
            have h2 : -inner ℝ u₀ (z i) - margin z u₀ = 0 :=
              (mul_eq_zero.mp (hsl i)).resolve_left hpos.ne'
            rw [hγdef]; linarith
          have e : a * sig z u₀ wt v a γ i (t : ℝ)
              = -Real.log (t : ℝ) + a * inner ℝ wt (z i) := by
            unfold sig
            rw [hsv, hvo i hpos]
            field_simp
            ring
          rw [e, Real.exp_add, Real.exp_neg, Real.exp_log ht0]
          ring
      rw [hK]
      have hdeep := hT₀ t (le_trans hTT₀ ht) i
      have := sample_term_le h (posInd_cases α i) hs hdeep
      have hb := hB i (t : ℝ) h3
      unfold eTerm at hb
      linarith
    have hsum : ∑ i, (φ' (inner ℝ (W t) (z i))
          - posInd α i * (c * (t : ℝ)⁻¹ * Real.exp (a * inner ℝ wt (z i))))
          * (-inner ℝ (r t) (z i)) ≤ SB * Fb θ (t : ℝ) := by
      rw [hSB, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hterm i
    -- the inner product with the step
    have hinner : inner ℝ (r t) Δ
        = (-(η * inner ℝ (r t) (G t)) - 1 / (a * γ * (t : ℝ)) * inner ℝ (r t) u₀)
          + (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) / (a * γ)
            * inner ℝ (r t) u₀
          - (q (t + 1) - q t) * inner ℝ (r t) v := by
      rw [hΔ, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hps]
      field_simp
      ring
    have hru := abs_real_inner_le_norm (r t) u₀
    rw [hu₀.1, mul_one] at hru
    have hrv := abs_real_inner_le_norm (r t) v
    have hqs0 : 0 ≤ q (t + 1) - q t := by rw [hqs, hlgs]; positivity
    have hI1 : (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) / (a * γ)
          * inner ℝ (r t) u₀ ≤ 1 / (a * γ) * (1 / (t : ℝ) ^ 2) * ‖r t‖ := by
      have h1 : inner ℝ (r t) u₀ ≤ ‖r t‖ := le_trans (le_abs_self _) hru
      have h1' : -‖r t‖ ≤ inner ℝ (r t) u₀ := by
        have := neg_abs_le (inner ℝ (r t) u₀); linarith
      set d := (1 / (t : ℝ) - (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ))) with hd
      have h3 : d / (a * γ) ≤ 1 / (a * γ) * (1 / (t : ℝ) ^ 2) := by
        rw [div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_left hd1 (by positivity)
      have h2 : 0 ≤ d / (a * γ) := div_nonneg hd0 haγ.le
      have h4 := mul_le_mul_of_nonneg_left h1 h2
      have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (r t))
      linarith
    have hI2 : -((q (t + 1) - q t) * inner ℝ (r t) v)
        ≤ 2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖ := by
      have h1 : -inner ℝ (r t) v ≤ ‖r t‖ * ‖v‖ := by
        have := neg_abs_le (inner ℝ (r t) v); linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hqs0
      have e : (q (t + 1) - q t) * (‖r t‖ * ‖v‖) = 2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖ := by
        rw [hqs]; ring
      linarith
    have hmain : -(η * inner ℝ (r t) (G t)) - 1 / (a * γ * (t : ℝ)) * inner ℝ (r t) u₀
        ≤ η / n * (SB * Fb θ (t : ℝ)) := by
      rw [hid]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    -- the size of the step
    have hdl0 : 0 ≤ Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) := by
      have := Real.log_le_log ht0 (by linarith : (t : ℝ) ≤ t + 1); linarith
    have hΔn : ‖Δ‖ ≤ η * ‖G t‖ + 1 / (a * γ) * (1 / (t : ℝ)) + 2 * ‖v‖ / a * (1 / (t : ℝ)) := by
      have h1 : ‖Δ‖ ≤ ‖η • G t‖ + ‖(p (t + 1) - p t) • u₀‖ + ‖(q (t + 1) - q t) • v‖ := by
        rw [hΔ]
        have a1 := norm_sub_le (-(η • G t) - (p (t + 1) - p t) • u₀) ((q (t + 1) - q t) • v)
        have a2 := norm_sub_le (-(η • G t)) ((p (t + 1) - p t) • u₀)
        rw [norm_neg] at a2
        linarith
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hη, hu₀.1, mul_one, abs_of_nonneg hqs0, hps,
        abs_of_nonneg (div_nonneg hdl0 haγ.le)] at h1
      have h2 : (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) / (a * γ)
          ≤ 1 / (a * γ) * (1 / (t : ℝ)) := by
        rw [div_eq_mul_one_div _ (a * γ), mul_comm]
        exact mul_le_mul_of_nonneg_left hdl (by positivity)
      have h3 : (q (t + 1) - q t) * ‖v‖ ≤ 2 * ‖v‖ / a * (1 / (t : ℝ)) := by
        rw [hqs, hlgs]
        have : 2 * (Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ))) / a * ‖v‖
            = 2 * ‖v‖ / a * (Real.log (Real.log ((t : ℝ) + 1)) - Real.log (Real.log (t : ℝ))) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hg1 (by positivity)
      linarith
    have hΔ2 : ‖Δ‖ ^ 2 ≤ 3 * (η ^ 2 * ‖G t‖ ^ 2) + c₃ * (1 / (t : ℝ) ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg Δ) hΔn 2
      have h2 := sq_add3_le (η * ‖G t‖) (1 / (a * γ) * (1 / (t : ℝ))) (2 * ‖v‖ / a * (1 / (t : ℝ)))
      have e : 3 * ((η * ‖G t‖) ^ 2 + (1 / (a * γ) * (1 / (t : ℝ))) ^ 2
          + (2 * ‖v‖ / a * (1 / (t : ℝ))) ^ 2)
          = 3 * (η ^ 2 * ‖G t‖ ^ 2) + c₃ * (1 / (t : ℝ) ^ 2) := by
        rw [hc₃]; field_simp; ring
      linarith
    rw [er, norm_add_sq_real]
    have eb : bS t * ‖r t‖ = 2 * (1 / (a * γ) * (1 / (t : ℝ) ^ 2) * ‖r t‖)
        + 2 * (2 * ‖v‖ / a * (lg (t + 1) - lg t) * ‖r t‖) := by
      simp only [hbSdef]; ring
    have ea : aS t = 2 * (η / n * (SB * Fb θ (t : ℝ))) + (3 * (η ^ 2 * ‖G t‖ ^ 2)
        + c₃ * (1 / (t : ℝ) ^ 2)) := by
      simp only [haSdef]; ring
    rw [hinner, ea, eb]
    linarith
  -- summability
  have shift : ∀ f : ℕ → ℝ, Summable f → Summable (fun j : ℕ => f (T + j)) := fun f hf => by
    have := (summable_nat_add_iff T).mpr hf
    simpa [add_comm] using this
  have hR := shift _ (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + θ))
  have hGs := shift _ (summable_sq_norm_gradGen h z hL w₀ hη hηβ)
  have hQ := shift _ (Real.summable_one_div_nat_pow.mpr one_lt_two)
  set SR := ∑' j : ℕ, ((((T + j : ℕ) : ℝ)) ^ (1 + θ))⁻¹ with hSR
  set SG := ∑' j : ℕ, ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ (T + j))‖ ^ 2 with hSG
  set SQ := ∑' j : ℕ, 1 / (((T + j : ℕ) : ℝ)) ^ 2 with hSQ
  have hTk : ∀ k : ℕ, T ≤ T + k := fun k => Nat.le_add_right T k
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((T + k : ℕ) : ℝ) := fun k => by linarith [ht3 _ (hTk k)]
  have haS0 : ∀ k, 0 ≤ aS (T + k) := fun k => by
    have := Fb_nonneg θ (hpos k).le
    simp only [haSdef]; positivity
  have hdlg : ∀ k, 0 ≤ lg (T + k + 1) - lg (T + k) := fun k => by
    have h := (loglog_succ_sub_le (ht3 _ (hTk k))).1
    have hc : ((T + k + 1 : ℕ) : ℝ) = ((T + k : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [hlgdef, hc]; exact h
  have hbS0 : ∀ k, 0 ≤ bS (T + k) := fun k => by
    have := hdlg k
    simp only [hbSdef]; positivity
  have hrec := sq_step_bound (fun k => ‖r (T + k)‖) (fun k => aS (T + k)) (fun k => bS (T + k)) 0
    (fun k => norm_nonneg _) (fun k => haS0 k) (fun k => hbS0 k)
    (fun k => by simpa [zero_add, add_assoc] using hstep (T + k) (hTk k))
  have hsumA : ∀ k, ∑ j ∈ Finset.range k, aS (T + j)
      ≤ 2 * (η / n) * SB * (SR + 1 / Real.log ((T : ℝ) - 1)) + 3 * (η ^ 2 * SG) + c₃ * SQ := by
    intro k
    have e : ∑ j ∈ Finset.range k, aS (T + j)
        = 2 * (η / n) * SB * (∑ j ∈ Finset.range k, ((((T + j : ℕ) : ℝ)) ^ (1 + θ))⁻¹
            + ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2))
          + 3 * (η ^ 2 * ∑ j ∈ Finset.range k,
              ‖gradGenLoss φ' z (gdGenFrom φ' z η w₀ (T + j))‖ ^ 2)
          + c₃ * ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ)) ^ 2 := by
      simp only [haSdef, Fb, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [rpow_inv_eq_exp (hpos j)]
    rw [e]
    have h1 := hR.sum_le_tsum (Finset.range k) (fun j _ => by
      have := hpos j; positivity)
    have h2 := hGs.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
    have h3 := hQ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
    have h4 := sum_inv_mul_log_sq_le T hT3 k
    have h5 : 0 ≤ 1 / Real.log (((T + k : ℕ) : ℝ) - 1) := by
      have : (2 : ℝ) ≤ ((T + k : ℕ) : ℝ) - 1 := by linarith [ht3 _ (hTk k)]
      have := Real.log_pos (by linarith : (1 : ℝ) < ((T + k : ℕ) : ℝ) - 1)
      positivity
    have hk : 0 ≤ 2 * (η / n) * SB := by positivity
    rw [← hSR] at h1
    rw [← hSG] at h2
    rw [← hSQ] at h3
    have h6 : ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ) * Real.log ((T + j : ℕ) : ℝ) ^ 2)
        ≤ 1 / Real.log ((T : ℝ) - 1) := by linarith
    have m1 := mul_le_mul_of_nonneg_left (add_le_add h1 h6) hk
    have m2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ η ^ 2)
    have m3 := mul_le_mul_of_nonneg_left h3 hc₃0
    linarith
  have hsumB : ∀ k, ∑ j ∈ Finset.range k, bS (T + j)
      ≤ 2 / (a * γ) * SQ + 4 * ‖v‖ / a * (lg (T + k) - lg T) := by
    intro k
    have e : ∑ j ∈ Finset.range k, bS (T + j)
        = 2 / (a * γ) * ∑ j ∈ Finset.range k, 1 / (((T + j : ℕ) : ℝ)) ^ 2
          + 4 * ‖v‖ / a * ∑ j ∈ Finset.range k, (lg (T + (j + 1)) - lg (T + j)) := by
      simp only [hbSdef, Finset.sum_add_distrib, Finset.mul_sum]
      rfl
    rw [e, Finset.sum_range_sub (fun j => lg (T + j)) k]
    simp only [add_zero]
    have h3 := hQ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
    rw [← hSQ] at h3
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 / (a * γ))
    linarith
  set C₀ := 1 + ‖r T‖ + (2 * (η / n) * SB * (SR + 1 / Real.log ((T : ℝ) - 1))
    + 3 * (η ^ 2 * SG) + c₃ * SQ) + 2 / (a * γ) * SQ with hC₀
  refine ⟨T, a * γ * (C₀ + ‖wt‖), hT3, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  have hx := hrec k
  simp only [zero_add, add_zero] at hx
  rw [Finset.sum_add_distrib] at hx
  have hrk : ‖r (T + k)‖ ≤ C₀ + 4 * ‖v‖ / a * lg (T + k) := by
    have := hsumA k
    have := hsumB k
    have := hlg0 T le_rfl
    have : 0 ≤ 4 * ‖v‖ / a * lg T := by positivity
    linarith [hC₀]
  -- undo the decomposition
  have hdec : (a * γ) • W (T + k) - Real.log (((T + k : ℕ) : ℝ)) • u₀
      = (a * γ) • r (T + k) + (a * γ) • wt + (a * γ * q (T + k)) • v := by
    rw [hWr (T + k)]
    have e : a * γ * p (T + k) = Real.log (((T + k : ℕ) : ℝ)) := by
      simp only [hpdef]; field_simp
    simp only [smul_add, smul_smul, e]
    abel
  have hq0 : 0 ≤ a * γ * q (T + k) := by
    have := hlg0 _ (hTk k); simp only [hqdef]; positivity
  show ‖(a * γ) • W (T + k) - Real.log (((T + k : ℕ) : ℝ)) • u₀‖ ≤ _
  rw [hdec]
  have n1 := norm_add₃_le (a := (a * γ) • r (T + k)) (b := (a * γ) • wt)
    (c := (a * γ * q (T + k)) • v)
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos haγ, abs_of_nonneg hq0] at n1
  have e1 : a * γ * q (T + k) * ‖v‖ = 2 * γ * ‖v‖ * lg (T + k) := by
    simp only [hqdef]; field_simp
  have m1 := mul_le_mul_of_nonneg_left hrk haγ.le
  have e2 : a * γ * (4 * ‖v‖ / a * lg (T + k)) = 4 * γ * ‖v‖ * lg (T + k) := by
    field_simp
  show _ ≤ a * γ * (C₀ + ‖wt‖) + 6 * γ * ‖v‖ * lg (T + k)
  nlinarith

end ImplicitBias
