/-
# M3p proofs, part 2: a certificate and a direction for the degenerate support vectors

Steps 1 and 2 of `docs/proof-M3p.md`, organised as one induction instead of a certificate
with the largest support (same mathematics):

* `cert_step`: for a certificate `α`, either there is `v` orthogonal to the samples with
  `α i > 0` and with `⟪v, z i⟫ ≤ -1` on the support vectors with `α i = 0`, or there is a
  certificate that is positive wherever `α` is and at one more index;
* `exists_cert_dir`: hence some certificate has such a `v` (induction on the number of
  indices where the certificate vanishes).
-/
import ImplicitBias.M3k.Duality
import ImplicitBias.M3m.Main

set_option maxHeartbeats 100000

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The span of the samples with positive weight. -/
def posSpan (z : Fin n → V) (α : Fin n → ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {x : V | ∃ i, 0 < α i ∧ x = z i}

theorem mem_posSpan (z : Fin n → V) (α : Fin n → ℝ) {i : Fin n} (h : 0 < α i) :
    z i ∈ posSpan z α := by
  unfold posSpan
  exact Submodule.subset_span ⟨i, h, rfl⟩

theorem exists_coeff_of_mem_posSpan (z : Fin n → V) (α : Fin n → ℝ) {x : V}
    (hx : x ∈ posSpan z α) :
    ∃ c : Fin n → ℝ, (∀ i, ¬ 0 < α i → c i = 0) ∧ x = ∑ i, c i • z i := by
  unfold posSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    refine ⟨Pi.single i 1, fun j hj => ?_, ?_⟩
    · have hne : j ≠ i := fun h => hj (by rw [h]; exact hi)
      exact Pi.single_eq_of_ne hne 1
    · rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_smul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ i) h
  | zero =>
    exact ⟨fun _ => 0, fun _ _ => rfl, (Finset.sum_eq_zero fun i _ => zero_smul ℝ (z i)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h1, rfl⟩ := hx
    obtain ⟨c₂, h2, rfl⟩ := hy
    refine ⟨fun i => c₁ i + c₂ i, fun i hi => ?_, ?_⟩
    · show c₁ i + c₂ i = 0
      rw [h1 i hi, h2 i hi, add_zero]
    · rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (add_smul _ _ _).symm
  | smul a x _ hx =>
    obtain ⟨c, h1, rfl⟩ := hx
    refine ⟨fun i => a * c i, fun i hi => ?_, ?_⟩
    · show a * c i = 0
      rw [h1 i hi, mul_zero]
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_smul a (c i) (z i)

/-- One step: a direction for the degenerate support vectors, or a certificate with larger
support. -/
theorem cert_step [FiniteDimensional ℝ V] (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) :
    (∃ v : V, (∀ i, 0 < α i → inner ℝ v (z i) = 0) ∧
        ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1) ∨
      (∃ β : Fin n → ℝ, (∀ i, 0 ≤ β i) ∧ u₀ = -∑ i, β i • z i ∧
        (∀ i, β i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
        (∀ i, 0 < α i → 0 < β i) ∧ ∃ k, α k = 0 ∧ 0 < β k) := by
  classical
  by_cases hZ : ∃ i₀, IsSupportVector z u₀ i₀ ∧ α i₀ = 0
  swap
  · left
    exact ⟨0, fun i _ => inner_zero_left _, fun i hi h0 => absurd ⟨i, hi, h0⟩ hZ⟩
  obtain ⟨i₀, hi₀, hαi₀⟩ := hZ
  haveI : CompleteSpace (posSpan z α) := FiniteDimensional.completeSpace ℝ _
  choose P hP q hq hzPq using fun i =>
    Submodule.exists_add_mem_mem_orthogonal (K := posSpan z α) (z i)
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n,
      f = fun i => if IsSupportVector z u₀ i ∧ α i = 0 then i else i₀ := ⟨_, rfl⟩
  have hfi : ∀ i, f i = if IsSupportVector z u₀ i ∧ α i = 0 then i else i₀ :=
    fun i => congrFun hf i
  have hfZ : ∀ i, IsSupportVector z u₀ (f i) ∧ α (f i) = 0 := by
    intro i
    by_cases h : IsSupportVector z u₀ i ∧ α i = 0
    · rw [hfi, if_pos h]
      exact h
    · rw [hfi, if_neg h]
      exact ⟨hi₀, hαi₀⟩
  have hfid : ∀ i, IsSupportVector z u₀ i → α i = 0 → f i = i := by
    intro i h1 h2
    rw [hfi, if_pos ⟨h1, h2⟩]
  obtain ⟨l, p, hl0, hl1, hp, hmin⟩ := exists_min_norm_comb (fun i => q (f i))
  have hp' : p = -∑ i, l i • q (f i) := hp
  have hpW : p ∈ (posSpan z α)ᗮ := by
    rw [hp']
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hq (f i)))
  have horth : ∀ x ∈ posSpan z α, inner ℝ p x = 0 := by
    intro x hx
    have h := ((posSpan z α).mem_orthogonal p).mp hpW x hx
    rw [real_inner_comm] at h
    exact h
  by_cases hp0 : p = 0
  swap
  · left
    have hpp : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp0) 2
    refine ⟨(‖p‖ ^ 2)⁻¹ • p, fun i hi => ?_, fun i hi h0 => ?_⟩
    · rw [real_inner_smul_left, horth _ (mem_posSpan z α hi), mul_zero]
    · rw [real_inner_smul_left]
      have hm : ‖p‖ ^ 2 ≤ -inner ℝ p (q (f i)) := hmin i
      rw [hfid i hi h0] at hm
      have e : inner ℝ p (z i) = inner ℝ p (q i) := by
        have e0 : inner ℝ p (z i) = inner ℝ p (P i + q i) := by rw [← hzPq i]
        rw [e0, inner_add_right, horth _ (hP i), zero_add]
      rw [e]
      have h1 : (‖p‖ ^ 2)⁻¹ * inner ℝ p (q i) ≤ (‖p‖ ^ 2)⁻¹ * (-‖p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hpp).le
      rw [mul_neg, inv_mul_cancel₀ hpp.ne'] at h1
      exact h1
  right
  have hsum0 : ∑ i, l i • q (f i) = 0 := by
    rw [hp0] at hp'
    exact neg_eq_zero.mp hp'.symm
  have hx : ∑ i, l i • z (f i) ∈ posSpan z α := by
    have e1 : ∑ i, l i • z (f i) = ∑ i, l i • P (f i) + ∑ i, l i • q (f i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_add, ← hzPq (f i)]
    rw [e1, hsum0, add_zero]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hP (f i))
  obtain ⟨c, hc0, hc⟩ := exists_coeff_of_mem_posSpan z α hx
  have hnn : ∀ (k i : Fin n), 0 ≤ (if f i = k then l i else 0) := by
    intro k i
    by_cases h : f i = k
    · rw [if_pos h]
      exact hl0 i
    · simp only [if_neg h, le_refl]
  obtain ⟨L, hL⟩ : ∃ L : Fin n → ℝ, L = fun k => ∑ i, if f i = k then l i else 0 :=
    ⟨_, rfl⟩
  have hLk : ∀ k, L k = ∑ i, if f i = k then l i else 0 := fun k => by rw [hL]
  have hL0 : ∀ k, 0 ≤ L k := fun k => by
    rw [hLk]
    exact Finset.sum_nonneg fun i _ => hnn k i
  have hLsum : ∑ k, L k • z k = ∑ i, l i • z (f i) := by
    have e1 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        L k • z k = ∑ i, (if f i = k then l i • z k else 0) := by
      intro k _
      rw [hLk, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : f i = k
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, zero_smul]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (f i) (fun k _ hk => if_neg (Ne.symm hk))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hLZ : ∀ k, ¬ (IsSupportVector z u₀ k ∧ α k = 0) → L k = 0 := by
    intro k hk
    rw [hLk]
    refine Finset.sum_eq_zero fun i _ => if_neg (fun h => hk ?_)
    rw [← h]
    exact hfZ i
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < l i := by
    by_contra hno
    have hle : ∑ i, l i ≤ 0 :=
      Finset.sum_nonpos fun i _ => not_lt.mp (fun h => hno ⟨i, h⟩)
    linarith
  have hLpos : 0 < L (f i₁) := by
    have h : (if f i₁ = f i₁ then l i₁ else 0) ≤ ∑ i, if f i = f i₁ then l i else 0 :=
      Finset.single_le_sum (f := fun i => if f i = f i₁ then l i else 0)
        (fun i _ => hnn (f i₁) i) (Finset.mem_univ i₁)
    rw [if_pos rfl] at h
    rw [hLk]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + ∑ k, |c k| / α k := ⟨_, rfl⟩
  have hS0 : 0 ≤ ∑ k, |c k| / α k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hα k)
  have hM0 : 0 < M := by
    rw [hM]
    linarith
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM0
  have hcM : ∀ k, 0 < α k → |c k| < M * α k := by
    intro k hk
    have h1 : |c k| / α k ≤ ∑ k, |c k| / α k :=
      Finset.single_le_sum (f := fun k => |c k| / α k)
        (fun j _ => div_nonneg (abs_nonneg (c j)) (hα j)) (Finset.mem_univ k)
    have h2 := mul_le_mul_of_nonneg_right h1 hk.le
    rw [div_mul_cancel₀ _ hk.ne'] at h2
    rw [hM]
    nlinarith [h2, hk]
  have hβpos : ∀ k, 0 < α k → 0 < α k + M⁻¹ * (L k - c k) := by
    intro k hk
    have h1 := hcM k hk
    have h2 := le_abs_self (c k)
    have h3 := hL0 k
    have h4 : M⁻¹ * (-(M * α k)) < M⁻¹ * (L k - c k) :=
      mul_lt_mul_of_pos_left (by linarith) hMi
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul] at h4
    linarith
  have hnot : ∀ k, α k = 0 → ¬ 0 < α k := by
    intro k hk h
    rw [hk] at h
    exact lt_irrefl (0 : ℝ) h
  refine ⟨fun k => α k + M⁻¹ * (L k - c k), fun k => ?_, ?_, fun k => ?_, fun k hk => ?_,
    f i₁, (hfZ i₁).2, ?_⟩
  · show 0 ≤ α k + M⁻¹ * (L k - c k)
    by_cases hk : 0 < α k
    · exact (hβpos k hk).le
    · have hα0 : α k = 0 := le_antisymm (not_lt.mp hk) (hα k)
      rw [hα0, hc0 k hk, sub_zero, zero_add]
      exact mul_nonneg hMi.le (hL0 k)
  · show u₀ = -∑ k, (α k + M⁻¹ * (L k - c k)) • z k
    have e : ∑ k, (α k + M⁻¹ * (L k - c k)) • z k
        = ∑ k, α k • z k + M⁻¹ • (∑ k, L k • z k - ∑ k, c k • z k) := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_smul, mul_smul, sub_smul]
    rw [e, hLsum, ← hc, sub_self, smul_zero, add_zero]
    exact hrep
  · show (α k + M⁻¹ * (L k - c k)) * (-inner ℝ u₀ (z k) - margin z u₀) = 0
    by_cases hk : IsSupportVector z u₀ k
    · have h' : -inner ℝ u₀ (z k) = margin z u₀ := hk
      rw [h', sub_self, mul_zero]
    · have hα0 := cert_eq_zero_of_not_support z hsl hk
      rw [hα0, hc0 k (hnot k hα0), hLZ k (fun h => hk h.1), sub_zero, mul_zero, add_zero,
        zero_mul]
  · exact hβpos k hk
  · show 0 < α (f i₁) + M⁻¹ * (L (f i₁) - c (f i₁))
    rw [(hfZ i₁).2, hc0 (f i₁) (hnot _ (hfZ i₁).2), sub_zero, zero_add]
    exact mul_pos hMi hLpos

/-- Some certificate `α` has a direction `v` orthogonal to the samples with `α i > 0` and
with `⟪v, z i⟫ ≤ -1` on the support vectors where `α` vanishes. -/
theorem exists_cert_dir [FiniteDimensional ℝ V] (z : Fin n → V) (hsep : Separable z) {u₀ : V}
    (hu₀ : IsMaxMarginDir z u₀) :
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ u₀ = -∑ i, α i • z i ∧
      (∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
      ∃ v : V, (∀ i, 0 < α i → inner ℝ v (z i) = 0) ∧
        ∀ i, IsSupportVector z u₀ i → α i = 0 → inner ℝ v (z i) ≤ -1 := by
  classical
  have key : ∀ d : ℕ, ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) → u₀ = -∑ i, α i • z i →
      (∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) →
      n - (Finset.univ.filter fun i => 0 < α i).card = d →
      ∃ α' : Fin n → ℝ, (∀ i, 0 ≤ α' i) ∧ u₀ = -∑ i, α' i • z i ∧
        (∀ i, α' i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) ∧
        ∃ v : V, (∀ i, 0 < α' i → inner ℝ v (z i) = 0) ∧
          ∀ i, IsSupportVector z u₀ i → α' i = 0 → inner ℝ v (z i) ≤ -1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro α hα hrep hsl hd
      rcases cert_step z hα hrep hsl with ⟨v, hv1, hv2⟩ | ⟨β, hβ, hrepβ, hslβ, hpos, k, hk0, hkpos⟩
      · exact ⟨α, hα, hrep, hsl, v, hv1, hv2⟩
      · have hss : (Finset.univ.filter fun i => 0 < α i)
            ⊆ (Finset.univ.filter fun i => 0 < β i) := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos i (Finset.mem_filter.mp hi).2⟩
        have hsub : (Finset.univ.filter fun i => 0 < α i)
            ⊂ (Finset.univ.filter fun i => 0 < β i) := by
          refine (Finset.ssubset_iff_of_subset hss).mpr
            ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkpos⟩, fun hmem => ?_⟩
          have h := (Finset.mem_filter.mp hmem).2
          rw [hk0] at h
          exact lt_irrefl (0 : ℝ) h
        have hlt := Finset.card_lt_card hsub
        have hle : (Finset.univ.filter fun i => 0 < β i).card ≤ n := by
          have h := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => 0 < β i)
          rwa [Fintype.card_fin] at h
        exact ih (n - (Finset.univ.filter fun i => 0 < β i).card) (by omega) β hβ hrepβ hslβ
          rfl
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  exact key _ α hα hrep hsl rfl

end ImplicitBias
