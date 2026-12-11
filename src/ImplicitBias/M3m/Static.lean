/-
# M3m proofs, part 1: `κ` on the span of the support vectors (M3m.0, M3m.1)

Paper plan: `docs/proof-M3m.md`.

* M3m.0: `wabs v = ∑ α i |⟪v, z i⟫|` is continuous and positively homogeneous. On the unit
  sphere of the span of the support vectors (compact in finite dimension) it attains its
  minimum, and the minimum is positive: if `wabs v = 0` then `v` is orthogonal to every
  support vector (weights positive there), hence to their span, in which it lies.
* M3m.1: for `w - ⟪w, u₀⟫ u₀ = p + q` with `p` in the span and `q` orthogonal to the support
  vectors, `α i |⟪p, z i⟫| = α i |⟪w - ⟪w, u₀⟫ u₀, z i⟫|` for every `i`, and the sum of the
  right sides is bounded as in the proof of M3j.1.
-/
import ImplicitBias.Spec.M3m
import ImplicitBias.M3i.Rates
import ImplicitBias.M3j.Certificate
import Mathlib.Topology.Algebra.Order.Group

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- The weighted sum `∑ α i |⟪v, z i⟫|`. -/
noncomputable def wabs (z : Fin n → V) (α : Fin n → ℝ) (v : V) : ℝ :=
  ∑ i, α i * |inner ℝ v (z i)|

theorem wabs_nonneg (z : Fin n → V) {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (v : V) :
    0 ≤ wabs z α v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hα i) (abs_nonneg _)

theorem continuous_wabs (z : Fin n → V) (α : Fin n → ℝ) : Continuous (wabs z α) := by
  have h : Continuous fun v : V => ∑ i, α i * |inner ℝ v (z i)| :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_id.inner continuous_const).abs
  exact h

theorem wabs_smul (z : Fin n → V) (α : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (v : V) :
    wabs z α (c • v) = c * wabs z α v := by
  unfold wabs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg hc]
  ring

variable [NeZero n]

/-- A certificate vanishes off the support vectors. -/
theorem cert_eq_zero_of_not_support (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) {i : Fin n}
    (h : ¬ IsSupportVector z u₀ i) : α i = 0 := by
  have h' : -inner ℝ u₀ (z i) ≠ margin z u₀ := h
  exact (mul_eq_zero.mp (hsl i)).resolve_right (sub_ne_zero.mpr h')

/-- If `wabs v = 0` and the weights are positive on the support vectors, `v` is orthogonal
to every support vector. -/
theorem orthToSupport_of_wabs_eq_zero (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hpos : ∀ i, IsSupportVector z u₀ i → 0 < α i) {v : V}
    (h : wabs z α v = 0) : OrthToSupport z u₀ v := by
  unfold OrthToSupport
  intro i hi
  unfold wabs at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hα j) (abs_nonneg (inner ℝ v (z j))))).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hall with h1 | h1
  · exact absurd h1 (hpos i hi).ne'
  · exact abs_eq_zero.mp h1

/-- The span of the support vectors, as a subspace. -/
def supportSpan (z : Fin n → V) (u₀ : V) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∃ i, IsSupportVector z u₀ i ∧ x = z i}

theorem mem_supportSpan (z : Fin n → V) {u₀ v : V} (hv : InSupportSpan z u₀ v) :
    v ∈ supportSpan z u₀ := by
  unfold supportSpan
  obtain ⟨c, hc, rfl⟩ := hv
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : IsSupportVector z u₀ i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i h, zero_smul]
    exact Submodule.zero_mem _

/-- A vector orthogonal to every support vector is orthogonal to their span. -/
theorem inner_eq_zero_of_mem_supportSpan (z : Fin n → V) {u₀ v : V}
    (hv : OrthToSupport z u₀ v) {x : V} (hx : x ∈ supportSpan z u₀) : inner ℝ v x = 0 := by
  unfold supportSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact hv i hi
  | zero => exact inner_zero_right v
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- **M3m.0 is proved.** -/
theorem m3m_0 [FiniteDimensional ℝ V] (z : Fin n → V) : M3m_0 z := by
  unfold M3m_0
  intro u₀ α hα hpos
  have hK : IsCompact ((supportSpan z u₀ : Set V) ∩ Metric.sphere (0 : V) 1) :=
    (isCompact_sphere (0 : V) 1).inter_left (supportSpan z u₀).isClosed_of_finiteDimensional
  -- a nonzero vector of the span, normalised, lies in the compact set
  have hnorm : ∀ v : V, v ∈ supportSpan z u₀ → v ≠ 0 →
      (‖v‖)⁻¹ • v ∈ (supportSpan z u₀ : Set V) ∩ Metric.sphere (0 : V) 1 := by
    intro v hv h0
    refine ⟨Submodule.smul_mem _ _ hv, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_pos_iff.mpr h0).ne']
  by_cases hne : ((supportSpan z u₀ : Set V) ∩ Metric.sphere (0 : V) 1).Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne (continuous_wabs z α).continuousOn
    have hκ : 0 < wabs z α v₀ := by
      refine lt_of_le_of_ne (wabs_nonneg z hα v₀) (fun h0 => ?_)
      have horth := orthToSupport_of_wabs_eq_zero z hα hpos h0.symm
      have hself := inner_eq_zero_of_mem_supportSpan z horth (SetLike.mem_coe.mp hv₀.1)
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hv₀.2] at hself
      norm_num at hself
    refine ⟨wabs z α v₀, hκ, fun v hv => ?_⟩
    show wabs z α v₀ * ‖v‖ ≤ wabs z α v
    by_cases h0 : v = 0
    · rw [h0, norm_zero, mul_zero]
      exact wabs_nonneg z hα 0
    · have hpos' : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hm := isMinOn_iff.mp hmin _ (hnorm v (mem_supportSpan z hv) h0)
      rw [wabs_smul z α (inv_nonneg.mpr hpos'.le) v] at hm
      have h1 := mul_le_mul_of_nonneg_right hm hpos'.le
      rw [mul_assoc, mul_comm (wabs z α v), ← mul_assoc, inv_mul_cancel₀ hpos'.ne',
        one_mul] at h1
      exact h1
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    show 1 * ‖v‖ ≤ wabs z α v
    have h0 : v = 0 := by
      by_contra h
      exact hne ⟨_, hnorm v (mem_supportSpan z hv) h⟩
    rw [h0, norm_zero, mul_zero]
    exact wabs_nonneg z hα 0

/-- The bound inside the proof of M3j.1, before `κ` is used:
`γ² ∑ α i |⟪w - ⟪w, u₀⟫ u₀, z i⟫| ≤ 2 (∑ α) C`. -/
theorem sum_abs_orth_le (z : Fin n → V) {u₀ : V} (hunit : ‖u₀‖ = 1)
    {α : Fin n → ℝ} {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hα : ∀ i, 0 ≤ α i)
    (hrep : u₀ = -∑ i, α i • z i) (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - γ) = 0)
    (w : V) (h0 : γ ^ 2 * (γ * ‖w‖ - margin z w) ≤ C) :
    γ ^ 2 * ∑ i, α i * |inner ℝ (w - inner ℝ w u₀ • u₀) (z i)| ≤ 2 * ((∑ i, α i) * C) := by
  have hγ2 : 0 < γ ^ 2 := pow_pos hγ 2
  have hv0 : inner ℝ (w - inner ℝ w u₀ • u₀) u₀ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hunit]
    ring
  have ha : inner ℝ w u₀ ≤ ‖w‖ := by
    have h := real_inner_le_norm w u₀
    rwa [hunit, mul_one] at h
  have hsumx : ∑ i, α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i) = 0 := by
    have h := inner_cert z hrep (w - inner ℝ w u₀ • u₀)
    rw [hv0] at h
    linarith
  have hper : ∀ i, γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) ≤ α i * C := by
    intro i
    have hx : inner ℝ (w - inner ℝ w u₀ • u₀) (z i)
        = inner ℝ w (z i) - inner ℝ w u₀ * inner ℝ u₀ (z i) := by
      rw [inner_sub_left, real_inner_smul_left]
    have p1 := mul_le_mul_of_nonneg_left (margin_le z w i) (mul_nonneg hγ2.le (hα i))
    have p2 := mul_le_mul_of_nonneg_left ha (mul_nonneg (pow_nonneg hγ.le 3) (hα i))
    have p3 := mul_le_mul_of_nonneg_left h0 (hα i)
    have p4 : γ ^ 2 * inner ℝ w u₀ * (α i * (-inner ℝ u₀ (z i) - γ)) = 0 := by
      rw [hsl i, mul_zero]
    rw [hx]
    nlinarith [p1, p2, p3, p4]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      γ ^ 2 * (α i * |inner ℝ (w - inner ℝ w u₀ • u₀) (z i)|)
        ≤ 2 * (α i * C) - γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) := by
    intro i _
    have hp := hper i
    have hαC := mul_nonneg (hα i) hC
    rcases le_total 0 (inner ℝ (w - inner ℝ w u₀ • u₀) (z i)) with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      linarith
    · rw [abs_of_nonpos hx0]
      nlinarith [hp, hαC]
  have hsum := Finset.sum_le_sum hterm
  have e2 : ∑ i, (2 * (α i * C) - γ ^ 2 * (α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i)))
      = 2 * ((∑ i, α i) * C)
        - γ ^ 2 * ∑ i, α i * inner ℝ (w - inner ℝ w u₀ • u₀) (z i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [e2, ← Finset.mul_sum, hsumx, mul_zero, sub_zero] at hsum
  exact hsum

/-- **M3m.1 is proved.** -/
theorem m3m_1 [FiniteDimensional ℝ V] (z : Fin n → V) : M3m_1 z :=
  fun hz hsep η hη hη1 u₀ hu₀ α κ _ hα hrep hsl hκv t p q hp hq hdec => by
    obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
    have hC : 0 ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η := by
      have h1 := mul_nonneg (sq_nonneg (margin z u₀)) (Real.log_natCast_nonneg n)
      linarith
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        α i * |inner ℝ p (z i)|
          = α i * |inner ℝ (gdExp z η t - inner ℝ (gdExp z η t) u₀ • u₀) (z i)| := by
      intro i _
      by_cases h : IsSupportVector z u₀ i
      · rw [hdec, inner_add_left, hq i h, add_zero]
      · rw [cert_eq_zero_of_not_support z hsl h, zero_mul, zero_mul]
    have hκp := hκv p hp
    rw [Finset.sum_congr rfl hterm] at hκp
    have hS := sum_abs_orth_le z hu₀.1 hγ hC hα hrep hsl (gdExp z η t)
      (margin_gap_gdExp_le z hz hu₀ hγ hη hη1 t)
    have h := mul_le_mul_of_nonneg_left hκp (sq_nonneg (margin z u₀))
    nlinarith [h, hS]

end ImplicitBias
