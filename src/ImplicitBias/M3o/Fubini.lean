/-
# M3o proofs, part 4: the exceptional set has measure zero (Steps 4 and 5 of `docs/proof-M3o.md`)

* `volume_hyperplane_eq_zero`: for `m₀ ≠ 0` the hyperplane `{x | ⟪m₀, x⟫ = -‖m₀‖²}` is
  null. It is the translate by `-m₀` of the orthogonal complement of `m₀`, a strict subspace
  (`Measure.addHaar_submodule`).
* `volume_bad_separable_eq_zero`: in `Fin (k + 1) → V`, the set of separable datasets that
  are exceptional at `j` is null. Split off the sample `j`
  (`MeasurableEquiv.piFinSuccAbove`, measure preserving); the set is measurable
  (`measurableSet_bad_separable`), so it is null as soon as every slice in the `j`-th sample
  is null (`Measure.measure_prod_null`, after swapping the two factors); by
  `slice_subset_hyperplane` each slice is empty or contained in a hyperplane.
-/
import ImplicitBias.Spec.M3o
import ImplicitBias.M3o.Slice
import ImplicitBias.M3o.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open MeasureTheory
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Step 4.** A hyperplane `{x | ⟪m₀, x⟫ = -‖m₀‖²}` with `m₀ ≠ 0` is null. -/
theorem volume_hyperplane_eq_zero {m₀ : V} (hm₀ : m₀ ≠ 0) :
    (volume : Measure V) {x : V | inner ℝ m₀ x = -‖m₀‖ ^ 2} = 0 := by
  have hs : (Submodule.span ℝ {m₀})ᗮ ≠ ⊤ := by
    intro htop
    have hmem : m₀ ∈ (Submodule.span ℝ {m₀})ᗮ := by
      rw [htop]
      exact Submodule.mem_top
    have h0 : inner ℝ m₀ m₀ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    exact hm₀ (inner_self_eq_zero.mp h0)
  have hnull := Measure.addHaar_submodule (volume : Measure V) _ hs
  have hpre := measure_preimage_add_right (volume : Measure V) m₀
    ((Submodule.span ℝ {m₀})ᗮ : Set V)
  refine measure_mono_null (fun x hx => ?_) (hpre.trans hnull)
  show x + m₀ ∈ (Submodule.span ℝ {m₀})ᗮ
  have hx' : inner ℝ m₀ x = -‖m₀‖ ^ 2 := hx
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right,
    real_inner_self_eq_norm_sq, hx']
  ring

/-- The dataset whose `j`-th sample is `x` and whose other samples are `r`. -/
def insertSample {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V) : Fin (k + 1) → V :=
  Fin.insertNth (α := fun _ : Fin (k + 1) => V) j x r

theorem insertSample_same {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V) :
    insertSample j x r j = x :=
  Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) => V) j x r

theorem insertSample_succAbove {k : ℕ} (j : Fin (k + 1)) (x : V) (r : Fin k → V) (i : Fin k) :
    insertSample j x r (j.succAbove i) = r i :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) => V) j x r i

/-- **Step 5.** The separable datasets that are exceptional at `j` form a null set. -/
theorem volume_bad_separable_eq_zero {k : ℕ} (j : Fin (k + 1)) :
    (volume : Measure (Fin (k + 1) → V))
      {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} = 0 := by
  obtain ⟨e, he_def⟩ : ∃ e : (Fin (k + 1) → V) ≃ᵐ V × (Fin k → V),
      e = MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => V) j := ⟨_, rfl⟩
  have he : MeasurePreserving e (volume : Measure (Fin (k + 1) → V))
      (volume : Measure (V × (Fin k → V))) := by
    rw [he_def]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => V) j
  have hsymm : ∀ (x : V) (r : Fin k → V), e.symm (x, r) = insertSample j x r := by
    intro x r
    rw [he_def]
    rfl
  have hS : MeasurableSet {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} :=
    measurableSet_bad_separable j
  have hT : MeasurableSet (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z}) :=
    e.symm.measurable hS
  -- transport to the product `V × (Fin k → V)`
  have hset : e ⁻¹' (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z})
      = {z : Fin (k + 1) → V | IsBad z j ∧ Separable z} := by
    ext z
    simp only [Set.mem_preimage, MeasurableEquiv.symm_apply_apply]
  have hpre := he.measure_preimage_equiv
    (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z})
  rw [hset] at hpre
  rw [hpre]
  -- swap the factors, then use Fubini for null sets
  show ((volume : Measure V).prod (volume : Measure (Fin k → V)))
    (e.symm ⁻¹' {z : Fin (k + 1) → V | IsBad z j ∧ Separable z}) = 0
  rw [← Measure.prod_swap, Measure.map_apply measurable_swap hT,
    Measure.measure_prod_null (measurable_swap hT)]
  refine Filter.Eventually.of_forall fun r => ?_
  show (volume : Measure V)
    {x : V | IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r))} = 0
  by_cases hne : ∃ x₀ : V,
      IsBad (insertSample j x₀ r) j ∧ Separable (insertSample j x₀ r)
  · obtain ⟨x₀, hb₀, hs₀⟩ := hne
    obtain ⟨m₀, hm₀, hH⟩ := slice_subset_hyperplane (insertSample j x₀ r) j hb₀ hs₀
    refine measure_mono_null (fun x hx => ?_) (volume_hyperplane_eq_zero hm₀)
    have hx' : IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r)) := hx
    rw [hsymm] at hx'
    have hagree : ∀ i, i ≠ j → insertSample j x r i = insertSample j x₀ r i := by
      intro i hi
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
      rw [insertSample_succAbove, insertSample_succAbove]
    have h := hH (insertSample j x r) hagree hx'.1
    rw [insertSample_same] at h
    exact h
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    have hx' : IsBad (e.symm (x, r)) j ∧ Separable (e.symm (x, r)) := hx
    rw [hsymm] at hx'
    exact absurd ⟨x, hx'⟩ hne

end ImplicitBias
