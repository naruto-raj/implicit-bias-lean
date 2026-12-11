/-
# M3m proofs, part 4: bounded remainder under positive dual weights (M3m.3)

Paper plan: `docs/proof-M3m.md`, last step. Split `w t = P + q` with `P` in the span of the
support vectors and `q` orthogonal to it (orthogonal decomposition in finite dimension).
Then `w t - ⟪w t, u₀⟫ u₀ = (P - ⟪w t, u₀⟫ u₀) + q`, and `u₀` lies in the span. M3m.1 (with `κ`
from M3m.0) bounds the first part, M3m.2 the second, and M3l.1 bounds `|γ ⟪w t, u₀⟫ - log t|`.
-/
import ImplicitBias.M3m.Dynamic
import ImplicitBias.M3l.Remainder
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- An element of the span of the support vectors has explicit coefficients. -/
theorem inSupportSpan_of_mem (z : Fin n → V) {u₀ x : V} (hx : x ∈ supportSpan z u₀) :
    InSupportSpan z u₀ x := by
  unfold supportSpan at hx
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

/-- With a dual certificate, `u₀` is a combination of support vectors. -/
theorem inSupportSpan_self (z : Fin n → V) {u₀ : V} {α : Fin n → ℝ}
    (hrep : u₀ = -∑ i, α i • z i)
    (hsl : ∀ i, α i * (-inner ℝ u₀ (z i) - margin z u₀) = 0) : InSupportSpan z u₀ u₀ := by
  refine ⟨fun i => -α i, fun i hi => ?_, ?_⟩
  · show -α i = 0
    rw [cert_eq_zero_of_not_support z hsl hi, neg_zero]
  · refine hrep.trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (neg_smul _ _).symm

/-- **M3m.3 is proved.** -/
theorem m3m_3 [FiniteDimensional ℝ V] (z : Fin n → V) : M3m_3 z := by
  unfold M3m_3
  intro hz hsep η hη hη1 u₀ hu₀ α hα hrep hsl hpos
  obtain ⟨v, hv1, hvpos⟩ := exists_pos_margin z hsep
  have hγ : 0 < margin z u₀ := lt_of_lt_of_le hvpos (hu₀.2 v hv1)
  have hγ2 : 0 < margin z u₀ ^ 2 := pow_pos hγ 2
  obtain ⟨κ, hκ, hκv⟩ := m3m_0 z u₀ α hα hpos
  obtain ⟨D, hD⟩ := m3m_2 z hz hsep η hη hη1 u₀ hu₀
  haveI : CompleteSpace (supportSpan z u₀) := FiniteDimensional.completeSpace ℝ _
  have hu₀span := inSupportSpan_self z hrep hsl
  refine ⟨margin z u₀
      * (2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η) / (κ * margin z u₀ ^ 2)
        + D)
      + (margin z u₀ ^ 2
          * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η)
        / margin z u₀ ^ 2, fun t ht => ?_⟩
  -- orthogonal decomposition of `w t`
  obtain ⟨P, hP, q, hq, hw⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := supportSpan z u₀) (gdExp z η t)
  have hPspan : InSupportSpan z u₀ P := inSupportSpan_of_mem z hP
  have hqorth : OrthToSupport z u₀ q := by
    unfold OrthToSupport
    intro i hi
    have hmem : z i ∈ supportSpan z u₀ := by
      unfold supportSpan
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have h := ((supportSpan z u₀).mem_orthogonal q).mp hq (z i) hmem
    rw [real_inner_comm] at h
    exact h
  have hqD := hD t P q hPspan hqorth hw
  have hpspan : InSupportSpan z u₀ (P - inner ℝ (gdExp z η t) u₀ • u₀) :=
    inSupportSpan_of_mem z
      (Submodule.sub_mem _ hP (Submodule.smul_mem _ _ (mem_supportSpan z hu₀span)))
  have hdec : gdExp z η t - inner ℝ (gdExp z η t) u₀ • u₀
      = (P - inner ℝ (gdExp z η t) u₀ • u₀) + q := by
    rw [sub_add_eq_add_sub, ← hw]
  have hp := m3m_1 z hz hsep η hη hη1 u₀ hu₀ α κ hκ hα hrep hsl hκv t
    (P - inner ℝ (gdExp z η t) u₀ • u₀) q hpspan hqorth hdec
  have g1 := (growth_gdExp z hz hsep hη hη1 hu₀ ht).1
  have hn := norm_smul_sub_smul_le hu₀.1 hγ (Real.log (t : ℝ)) (gdExp z η t)
  have htri : ‖gdExp z η t - inner ℝ (gdExp z η t) u₀ • u₀‖
      ≤ ‖P - inner ℝ (gdExp z η t) u₀ • u₀‖ + ‖q‖ := by
    rw [hdec]
    exact norm_add_le _ _
  have hpb : ‖P - inner ℝ (gdExp z η t) u₀ • u₀‖
      ≤ 2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)
        / (κ * margin z u₀ ^ 2) := by
    rw [le_div_iff₀ (mul_pos hκ hγ2)]
    linarith [hp]
  have hab : |margin z u₀ * inner ℝ (gdExp z η t) u₀ - Real.log (t : ℝ)|
      ≤ (margin z u₀ ^ 2
          * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η)
        / margin z u₀ ^ 2 := by
    rw [le_div_iff₀ hγ2]
    linarith [g1]
  have h1 := mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hpb hqD)) hγ.le
  linarith [hn, h1, hab]

end ImplicitBias
