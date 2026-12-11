/-
# M3o proofs, part 5: the statements M3o.0, M3o.1, M3o.2

* M3o.0: the union over `j` of the null sets of `ImplicitBias/M3o/Fubini.lean` is null;
  outside it, `cert_pos_of_not_isBad` applies.
* M3o.1, M3o.2: outside the same null set, M3k.0 provides a dual certificate, M3o.0 makes it
  positive on every support vector, and M3n.4, M3n.6 apply.
-/
import ImplicitBias.M3o.Fubini
import ImplicitBias.M3k.Duality
import ImplicitBias.M3n.Corollaries

open MeasureTheory
open scoped RealInnerProductSpace

namespace ImplicitBias

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- For almost every dataset, no sample is exceptional among separable datasets. -/
theorem ae_not_isBad (n : ℕ) [NeZero n] :
    ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)), ∀ j, ¬ (IsBad z j ∧ Separable z) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ae_all_iff]
  intro j
  exact measure_eq_zero_iff_ae_notMem.mp (volume_bad_separable_eq_zero (V := V) j)

/-- **M3o.0 is proved.** -/
theorem m3o_0 (n : ℕ) [NeZero n] : M3o_0 V n := by
  unfold M3o_0
  filter_upwards [ae_not_isBad V n] with z hz hsep u₀ hu₀ α hα hrep hsl i hi
  exact cert_pos_of_not_isBad z (fun j hb => hz j ⟨hb, hsep⟩) hsep hu₀ hα hrep hsl i hi

/-- **M3o.1 is proved.** -/
theorem m3o_1 (n : ℕ) [NeZero n] : M3o_1 V n := by
  unfold M3o_1
  have h0 := m3o_0 V n
  unfold M3o_0 at h0
  filter_upwards [h0] with z hz hnorm hsep L hL w₀ η hη hηL u₀ hu₀
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  exact m3n_4 z hnorm hsep L hL w₀ η hη hηL u₀ hu₀ α hα hrep hsl
    (hz hsep u₀ hu₀ α hα hrep hsl)

/-- **M3o.2 is proved.** -/
theorem m3o_2 (n : ℕ) [NeZero n] : M3o_2 V n := by
  unfold M3o_2
  have h0 := m3o_0 V n
  unfold M3o_0 at h0
  filter_upwards [h0] with z hz hnorm hsep w₀ η hη hstep u₀ hu₀
  obtain ⟨α, hα, hrep, hsl⟩ := m3k_0 z hsep u₀ hu₀
  exact m3n_6 z hnorm hsep w₀ η hη hstep u₀ hu₀ α hα hrep hsl
    (hz hsep u₀ hu₀ α hα hrep hsl)

end ImplicitBias
