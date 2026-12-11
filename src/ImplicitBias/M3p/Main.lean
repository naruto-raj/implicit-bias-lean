/-
# M3p proofs, part 4: M3p.0 to M3p.3

Steps 3 and 6 of `docs/proof-M3p.md`, and section 3.

* `kappa_posSpan` (as M3m.0, for the span of the samples with positive weight);
* `pos_part_le` (as `support_part_le` of M3n): the part of `w - ⟪w, u₀⟫ u₀` in that span is
  bounded;
* `m3p_0`: with the certificate and direction of `exists_cert_dir`, the hypotheses of
  `exists_orth_loglog` hold from some step on; assemble, and absorb the early steps;
* `m3p_1`, `m3p_2`, `m3p_3`: the step sizes of M3f, M3h, M3c, as in `M3n/Corollaries.lean`.

`maxHeartbeats` is raised to 400000 for `m3p_0` only (one long proof).
-/
import ImplicitBias.Spec.M3p
import ImplicitBias.M3p.Potential
import ImplicitBias.M3n.Corollaries

set_option maxHeartbeats 100000

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]
variable {φ φ' : ℝ → ℝ} {a c K : ℝ}

/-- `κ` on the span of the samples with positive weight. -/
theorem kappa_posSpan [FiniteDimensional ℝ V] (z : Fin n → V) {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ posSpan z α, κ * ‖x‖ ≤ wabs z α x := by
  have hK : IsCompact ((posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1) :=
    (isCompact_sphere (0 : V) 1).inter_left (posSpan z α).isClosed_of_finiteDimensional
  have hnorm : ∀ v : V, v ∈ posSpan z α → v ≠ 0 →
      (‖v‖)⁻¹ • v ∈ (posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1 := by
    intro v hv h0
    refine ⟨Submodule.smul_mem _ _ hv, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']
  by_cases hne : ((posSpan z α : Set V) ∩ Metric.sphere (0 : V) 1).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne (continuous_wabs z α).continuousOn
    have hκ : 0 < wabs z α v₀ := by
      refine lt_of_le_of_ne (wabs_nonneg z hα v₀) (fun h0 => ?_)
      have horth : ∀ i, 0 < α i → inner ℝ v₀ (z i) = 0 := by
        intro i hi
        have h' : wabs z α v₀ = 0 := h0.symm
        unfold wabs at h'
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => mul_nonneg (hα j) (abs_nonneg (inner ℝ v₀ (z j))))).mp h' i
          (Finset.mem_univ i)
        rcases mul_eq_zero.mp hall with h1 | h1
        · exact absurd h1 hi.ne'
        · exact abs_eq_zero.mp h1
      have hself := inner_eq_zero_of_mem_posSpan z horth (SetLike.mem_coe.mp hv₀.1)
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv₀.2] at hself
      norm_num at hself
    refine ⟨wabs z α v₀, hκ, fun v hv => ?_⟩
    by_cases h0 : v = 0
    · rw [h0, norm_zero, mul_zero]
      exact wabs_nonneg z hα 0
    · have hpos' : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hm := isMinOn_iff.mp hmin _ (hnorm v hv h0)
      rw [wabs_smul z α (inv_nonneg.mpr hpos'.le) v] at hm
      have h1 := mul_le_mul_of_nonneg_right hm hpos'.le
      rw [mul_assoc, mul_comm (wabs z α v), ← mul_assoc, inv_mul_cancel₀ hpos'.ne',
        one_mul] at h1
      exact h1
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    have h0 : v = 0 := by
      by_contra h
      exact hne ⟨_, hnorm v hv h⟩
    rw [h0, norm_zero, mul_zero]
    exact wabs_nonneg z hα 0

/-- The part of `w - ⟪w, u₀⟫ u₀` in the span of the samples with positive weight. -/
theorem pos_part_le (z : Fin n → V) {u₀ : V} (hunit : ‖u₀‖ = 1) (hγ : 0 < margin z u₀)
    {α : Fin n → ℝ} {κ C : ℝ} (hC : 0 ≤ C) (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0)
    (hκv : ∀ x ∈ posSpan z α, κ * ‖x‖ ≤ wabs z α x)
    (w : V) (h0 : margin z u₀ ^ 2 * (margin z u₀ * ‖w‖ - margin z w) ≤ C)
    {p q : V} (hp : p ∈ posSpan z α) (hq : ∀ i, 0 < α i → inner ℝ q (z i) = 0)
    (hdec : w - inner ℝ w u₀ • u₀ = p + q) :
    κ * margin z u₀ ^ 2 * ‖p‖ ≤ 2 * ((∑ i, α i) * C) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      α i * |inner ℝ p (z i)| = α i * |inner ℝ (w - inner ℝ w u₀ • u₀) (z i)| := by
    intro i _
    by_cases h : 0 < α i
    · rw [hdec, inner_add_left, hq i h, add_zero]
    · rw [le_antisymm (not_lt.mp h) (hα i), zero_mul, zero_mul]
  have hκp := hκv p hp
  unfold wabs at hκp
  rw [Finset.sum_congr rfl hterm] at hκp
  have hS := sum_abs_orth_le z hunit hγ hC hα hrep hsl w h0
  have h := mul_le_mul_of_nonneg_left hκp (sq_nonneg (margin z u₀))
  nlinarith [h, hS]

set_option maxHeartbeats 400000 in
/-- **M3p.0 is proved.** -/
theorem m3p_0 [FiniteDimensional ℝ V] (z : Fin n → V) : M3p_0 z := by
  unfold M3p_0
  intro φ φ' a c K h hz hsep w₀ η hη htend u₀ hu₀
  obtain ⟨v₁, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v₁ hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  obtain ⟨α, hα, hrep, hsl, v, hvo, hvd⟩ := exists_cert_dir z hsep hu₀
  obtain ⟨κ, hκ, hκv⟩ := kappa_posSpan z hα
  obtain ⟨T₁, D, hT₁, hg⟩ := exists_growth h z hz hsep hη htend hu₀
  obtain ⟨Td, ε, Kd, hTd, hε, hKd, hdec⟩ := exists_decay_gen h z hz hsep hη htend hu₀
  obtain ⟨T₂, hc, _, _, _⟩ := exists_restart h z hη htend
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = inner ℝ (gdGenFrom φ' z η w₀ T₂)
      (z ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) := ⟨_, rfl⟩
  have hs₀ : c * φ s₀ ≤ 1 / 2 := by
    rw [hs₀def]
    exact c_mul_le_half h z (gdGenFrom φ' z η w₀ T₂) hc ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  obtain ⟨B, hB, hφ'⟩ := h.exists_deriv_le_mul_exp hs₀
  obtain ⟨T₃, hT₃⟩ := exists_log_ge (D - s₀)
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ, T = max (max T₁ Td) (max T₃ 3) := ⟨_, rfl⟩
  have hTT₁ : T₁ ≤ T := by
    rw [hTdef]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hTTd : Td ≤ T := by
    rw [hTdef]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hTT₃ : T₃ ≤ T := by
    rw [hTdef]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hT3 : 3 ≤ T := by
    rw [hTdef]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  -- the decomposition of every iterate
  haveI : CompleteSpace (posSpan z α) := FiniteDimensional.completeSpace ℝ _
  choose P hP q hqW hPq using fun t =>
    Submodule.exists_add_mem_mem_orthogonal (K := posSpan z α) (gdGenFrom φ' z η w₀ t)
  have hq : ∀ t i, 0 < α i → inner ℝ (q t) (z i) = 0 := by
    intro t i hi
    have h1 := ((posSpan z α).mem_orthogonal (q t)).mp (hqW t) (z i) (mem_posSpan z α hi)
    rw [real_inner_comm] at h1
    exact h1
  have hu₀W : u₀ ∈ posSpan z α := by
    have hmem : -∑ i, α i • z i ∈ posSpan z α := by
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_)
      by_cases hi : 0 < α i
      · exact Submodule.smul_mem _ _ (mem_posSpan z α hi)
      · rw [le_antisymm (not_lt.mp hi) (hα i), zero_smul]
        exact Submodule.zero_mem _
    rw [← hrep] at hmem
    exact hmem
  obtain ⟨Dp, hDpdef⟩ : ∃ Dp : ℝ, Dp
      = 2 * ((∑ i, α i) * (margin z u₀ ^ 2 * (2 * D))) / (κ * margin z u₀ ^ 2) := ⟨_, rfl⟩
  have ht0 : ∀ k, (0 : ℝ) < ((T + k : ℕ) : ℝ) := fun k =>
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_trans hT3 (Nat.le_add_right T k)))
  have hfacts : ∀ k,
      Real.log ((T + k : ℕ) : ℝ) - D ≤ margin z (gdGenFrom φ' z η w₀ (T + k))
      ∧ margin z (gdGenFrom φ' z η w₀ (T + k))
          ≤ margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀
      ∧ |margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀
          - Real.log ((T + k : ℕ) : ℝ)| ≤ D
      ∧ gdGenFrom φ' z η w₀ (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀
          = (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) + q (T + k)
      ∧ ‖P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀‖ ≤ Dp := by
    intro k
    obtain ⟨g1, g2⟩ := hg (T + k) (le_trans hTT₁ (Nat.le_add_right T k))
    have hm := margin_le_mul_inner z hsep hu₀ (gdGenFrom φ' z η w₀ (T + k))
    have hN := real_inner_le_norm (gdGenFrom φ' z η w₀ (T + k)) u₀
    rw [hu₀.1, mul_one] at hN
    have hγN := mul_le_mul_of_nonneg_left hN hγ.le
    have hab : |margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀
        - Real.log ((T + k : ℕ) : ℝ)| ≤ D := abs_le.mpr ⟨by linarith, by linarith⟩
    have hD0 : 0 ≤ D := le_trans (abs_nonneg _) hab
    have hpW : P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀ ∈ posSpan z α :=
      Submodule.sub_mem _ (hP (T + k)) (Submodule.smul_mem _ _ hu₀W)
    have hdecomp : gdGenFrom φ' z η w₀ (T + k)
          - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀
        = (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) + q (T + k) := by
      rw [sub_add_eq_add_sub, ← hPq (T + k)]
    have h0 : margin z u₀ ^ 2
        * (margin z u₀ * ‖gdGenFrom φ' z η w₀ (T + k)‖ - margin z (gdGenFrom φ' z η w₀ (T + k)))
        ≤ margin z u₀ ^ 2 * (2 * D) :=
      mul_le_mul_of_nonneg_left (by linarith) hγ2.le
    have hC : 0 ≤ margin z u₀ ^ 2 * (2 * D) := mul_nonneg hγ2.le (by linarith)
    have hp := pos_part_le z hu₀.1 hγ hC hα hrep hsl hκv (gdGenFrom φ' z η w₀ (T + k)) h0
      hpW (hq (T + k)) hdecomp
    have hpb : ‖P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀‖ ≤ Dp := by
      rw [hDpdef, le_div_iff₀ (mul_pos hκ hγ2)]
      linarith [hp]
    exact ⟨g1, hm, hab, hdecomp, hpb⟩
  have hbelow : ∀ k i,
      inner ℝ (gdGenFrom φ' z η w₀ (T + k)) (z i) ≤ D - Real.log ((T + k : ℕ) : ℝ)
      ∧ inner ℝ (gdGenFrom φ' z η w₀ (T + k)) (z i) ≤ s₀ := by
    intro k i
    obtain ⟨g1, _⟩ := hfacts k
    have hmi := margin_le z (gdGenFrom φ' z η w₀ (T + k)) i
    have hL := hT₃ (T + k) (le_trans hTT₃ (Nat.le_add_right T k))
    exact ⟨by linarith, by linarith⟩
  have hEk : ∀ k i, φ' (inner ℝ (gdGenFrom φ' z η w₀ (T + k)) (z i))
      ≤ B * Real.exp D * (((T + k : ℕ) : ℝ))⁻¹ := by
    intro k i
    obtain ⟨b1, b2⟩ := hbelow k i
    have h1 := hφ' _ b2
    have h2 := Real.exp_le_exp.mpr b1
    have e : Real.exp (D - Real.log ((T + k : ℕ) : ℝ))
        = Real.exp D * (((T + k : ℕ) : ℝ))⁻¹ := by
      rw [Real.exp_sub, Real.exp_log (ht0 k), div_eq_mul_inv]
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    rw [← mul_assoc] at h3
    exact le_trans h1 h3
  have hDk : ∀ k i, IsSupportVector z u₀ i → α i = 0 →
      φ' (inner ℝ (gdGenFrom φ' z η w₀ (T + k)) (z i))
        ≤ B * Real.exp (D + Dp) / ((T + k : ℕ) : ℝ)
          * Real.exp (inner ℝ (q (T + k)) (z i)) := by
    intro k i hi _
    obtain ⟨g1, hm, _, hdecomp, hpb⟩ := hfacts k
    obtain ⟨_, b2⟩ := hbelow k i
    have h1 := hφ' _ b2
    have hwt : gdGenFrom φ' z η w₀ (T + k)
        = inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀
          + ((P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) + q (T + k)) := by
      rw [← hdecomp]
      abel
    have e := congrArg (fun x => inner ℝ x (z i)) hwt
    simp only [inner_add_left, real_inner_smul_left] at e
    have hi' : -inner ℝ u₀ (z i) = margin z u₀ := hi
    have h5 : inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ * inner ℝ u₀ (z i)
        = -(margin z u₀ * inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀) := by
      have h6 : inner ℝ u₀ (z i) = -margin z u₀ := by linarith
      rw [h6]
      ring
    have hpz : inner ℝ (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) (z i)
        ≤ Dp := by
      have h2 := abs_real_inner_le_norm
        (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) (z i)
      have h3 := mul_le_mul_of_nonneg_left (hz i)
        (norm_nonneg (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀))
      have h4 := le_abs_self
        (inner ℝ (P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀) (z i))
      linarith
    have hs : inner ℝ (gdGenFrom φ' z η w₀ (T + k)) (z i)
        ≤ (D + Dp - Real.log ((T + k : ℕ) : ℝ)) + inner ℝ (q (T + k)) (z i) := by
      linarith [e, h5, hm, g1, hpz]
    have h2 := Real.exp_le_exp.mpr hs
    have e2 : Real.exp ((D + Dp - Real.log ((T + k : ℕ) : ℝ))
          + inner ℝ (q (T + k)) (z i))
        = Real.exp (D + Dp) / ((T + k : ℕ) : ℝ)
          * Real.exp (inner ℝ (q (T + k)) (z i)) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_log (ht0 k)]
    rw [e2] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    have e3 : B * (Real.exp (D + Dp) / ((T + k : ℕ) : ℝ)
          * Real.exp (inner ℝ (q (T + k)) (z i)))
        = B * Real.exp (D + Dp) / ((T + k : ℕ) : ℝ)
          * Real.exp (inner ℝ (q (T + k)) (z i)) := by
      ring
    rw [e3] at h3
    exact le_trans h1 h3
  obtain ⟨C, hC⟩ := exists_orth_loglog z hz h.deriv_pos hα hvo hvd hη (gdGenFrom φ' z η w₀) P q
    (fun t => rfl) hP hq hPq T hT3 (mul_nonneg hB (Real.exp_pos D).le) hKd hε
    (mul_nonneg hB (Real.exp_pos (D + Dp)).le) hEk
    (fun k i hi => hdec (T + k) (le_trans hTTd (Nat.le_add_right T k)) i hi) hDk
  have hD0 : 0 ≤ D := by
    obtain ⟨_, _, hab, _⟩ := hfacts 0
    exact le_trans (abs_nonneg _) hab
  have hDp0 : 0 ≤ Dp := by
    obtain ⟨_, _, _, _, hpb⟩ := hfacts 0
    exact le_trans (norm_nonneg _) hpb
  obtain ⟨D', hD'def⟩ : ∃ D' : ℝ, D' = margin z u₀ * (Dp + |C| + 6 * ‖v‖) + D := ⟨_, rfl⟩
  have hmain : ∀ k,
      ‖margin z u₀ • gdGenFrom φ' z η w₀ (T + k) - Real.log ((T + k : ℕ) : ℝ) • u₀‖
        ≤ D' * (1 + Real.log (Real.log ((T + k : ℕ) : ℝ))) := by
    intro k
    obtain ⟨_, _, hab, hdecomp, hpb⟩ := hfacts k
    have hn := norm_smul_sub_smul_le hu₀.1 hγ (Real.log ((T + k : ℕ) : ℝ))
      (gdGenFrom φ' z η w₀ (T + k))
    have htri : ‖gdGenFrom φ' z η w₀ (T + k)
          - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀‖
        ≤ ‖P (T + k) - inner ℝ (gdGenFrom φ' z η w₀ (T + k)) u₀ • u₀‖ + ‖q (T + k)‖ := by
      rw [hdecomp]
      exact norm_add_le _ _
    have hqk := hC k
    have h3 : (3 : ℝ) ≤ ((T + k : ℕ) : ℝ) := by
      exact_mod_cast le_trans hT3 (Nat.le_add_right T k)
    have hlg : 0 ≤ Real.log (Real.log ((T + k : ℕ) : ℝ)) :=
      Real.log_nonneg (one_lt_log_of_three_le h3).le
    have hv0 := norm_nonneg v
    have h1 := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hpb hqk)) hγ.le
    have h2 := mul_nonneg (mul_nonneg hγ.le (add_nonneg hDp0 (abs_nonneg C))) hlg
    have h4 := mul_nonneg hD0 hlg
    have h5 := mul_nonneg hγ.le (sub_nonneg.mpr (le_abs_self C))
    have h6 := mul_nonneg hγ.le hv0
    rw [hD'def]
    nlinarith [hn, h1, h2, h4, h5, h6, hab]
  obtain ⟨D'', hD''⟩ := exists_bound_of_eventually
    (fun t => ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
      - D' * (1 + Real.log (Real.log (t : ℝ)))) T 0
    (fun t ht => by
      show ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
        - D' * (1 + Real.log (Real.log (t : ℝ))) ≤ 0
      have et : T + (t - T) = t := by omega
      have h1 := hmain (t - T)
      rw [et] at h1
      linarith)
  refine ⟨|D''| + D', fun t ht => ?_⟩
  have h1 : ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
      - D' * (1 + Real.log (Real.log (t : ℝ))) ≤ D'' := hD'' t
  have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlg : 0 ≤ Real.log (Real.log (t : ℝ)) :=
    Real.log_nonneg (one_lt_log_of_three_le h3).le
  have h2 := mul_nonneg (abs_nonneg D'') hlg
  have h4 := le_abs_self D''
  nlinarith [h1, h2, h4]

/-- **M3p.1 is proved.** -/
theorem m3p_1 [FiniteDimensional ℝ V] (z : Fin n → V) : M3p_1 z := by
  unfold M3p_1
  intro hz hsep L hL w₀ η hη hηL u₀ hu₀
  obtain ⟨_, _, e3, e4⟩ := m3g_5 z
  have htend' := m3f_0 z L hL hsep w₀ η hη hηL
  have hfun : (fun t => genLoss (fun s => Real.log (1 + Real.exp s)) z
        (gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t))
      = fun t => logisticLoss z (gdLogisticFrom z η w₀ t) :=
    funext fun t => by simp only [e4, e3]
  have htend : Tendsto (fun t => genLoss (fun s => Real.log (1 + Real.exp s)) z
      (gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t)) atTop (𝓝 0) := by
    rw [hfun]
    exact htend'
  obtain ⟨D, hD⟩ := m3p_0 z (fun s => Real.log (1 + Real.exp s))
    (fun s => Real.exp s / (1 + Real.exp s)) (1 / 2) 1 1 m3g_3 hz hsep w₀ η hη htend
    u₀ hu₀
  refine ⟨D, fun t ht => ?_⟩
  have h := hD t ht
  rw [e4] at h
  exact h

/-- **M3p.2 is proved.** -/
theorem m3p_2 [FiniteDimensional ℝ V] (z : Fin n → V) : M3p_2 z := by
  unfold M3p_2
  intro φ φ' a c K β h hβ hsm hz hsep w₀ η hη hηβ u₀ hu₀
  have htend := m3h_0 z φ φ' a c K β h hβ hsm hz hsep w₀ η hη hηβ
  exact m3p_0 z φ φ' a c K h hz hsep w₀ η hη htend u₀ hu₀

/-- **M3p.3 is proved.** -/
theorem m3p_3 [FiniteDimensional ℝ V] (z : Fin n → V) : M3p_3 z := by
  unfold M3p_3
  intro hz hsep w₀ η hη hstep u₀ hu₀
  obtain ⟨e1, e2, _, _⟩ := m3g_5 z
  have htend' := m3c_3 z hz hsep w₀ η hη hstep
  have hfun : (fun t => genLoss Real.exp z (gdGenFrom Real.exp z η w₀ t))
      = fun t => expLoss z (gdExpFrom z η w₀ t) :=
    funext fun t => by simp only [e2, e1]
  have htend : Tendsto (fun t => genLoss Real.exp z (gdGenFrom Real.exp z η w₀ t))
      atTop (𝓝 0) := by
    rw [hfun]
    exact htend'
  obtain ⟨D, hD⟩ := m3p_0 z Real.exp Real.exp 1 0 1 m3g_2 hz hsep w₀ η hη htend u₀ hu₀
  refine ⟨D, fun t ht => ?_⟩
  have h := hD t ht
  rw [e2] at h
  exact h

end ImplicitBias
