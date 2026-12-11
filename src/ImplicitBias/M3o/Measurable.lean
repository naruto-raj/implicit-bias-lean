/-
# M3o proofs, part 3: the exceptional set is measurable (Step 2 of `docs/proof-M3o.md`)

* the simplex `{β | β ≥ 0, ∑ β = 1}` in `Fin n → ℝ` is compact (`isCompact_simplexSet`);
* `{z | IsBad z j}` is closed: it is the projection, along the compact simplex, of a set
  defined by equalities and inequalities between continuous functions
  (`isClosed_setOf_isBad`);
* `{z | Separable z}` is open: a union over `u` of finite intersections of open sets
  (`isOpen_setOf_separable`);
* so `{z | IsBad z j ∧ Separable z}` is measurable (`measurableSet_bad_separable`).
-/
import ImplicitBias.M3o.Bad
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped RealInnerProductSpace

namespace ImplicitBias

variable {n : ℕ}

/-- The standard simplex of `Fin n → ℝ`, written out. -/
def simplexSet (n : ℕ) : Set (Fin n → ℝ) :=
  {β | (∀ k, 0 ≤ β k) ∧ ∑ k, β k = 1}

theorem isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) := by
  have hclosed : IsClosed (simplexSet n) := by
    have h : simplexSet n
        = (⋂ k : Fin n, {β : Fin n → ℝ | 0 ≤ β k}) ∩ {β : Fin n → ℝ | ∑ k, β k = 1} := by
      ext β
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact Iff.rfl
    rw [h]
    exact (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)).inter
      (isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const)
  have hsub : simplexSet n ⊆ Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
    intro β hβ
    obtain ⟨h0, h1⟩ := hβ
    refine Set.mem_univ_pi.mpr fun k => ⟨h0 k, ?_⟩
    have hle : β k ≤ ∑ i, β i :=
      Finset.single_le_sum (f := fun i => β i) (fun i _ => h0 i) (Finset.mem_univ k)
    rw [h1] at hle
    exact hle
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hclosed hsub

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NeZero n]

/-- **`{z | IsBad z j}` is closed.** -/
theorem isClosed_setOf_isBad (j : Fin n) : IsClosed {z : Fin n → V | IsBad z j} := by
  haveI : CompactSpace (simplexSet n) := isCompact_iff_compactSpace.mp (isCompact_simplexSet n)
  have hm : Continuous (fun p : (Fin n → V) × simplexSet n => -∑ i, p.2.1 i • p.1 i) := by
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)
  have hC : IsClosed
      (({p : (Fin n → V) × simplexSet n | p.2.1 j = 0}
        ∩ (⋂ k : Fin n, {p : (Fin n → V) × simplexSet n |
            ‖-∑ i, p.2.1 i • p.1 i‖ ^ 2 ≤ -inner ℝ (-∑ i, p.2.1 i • p.1 i) (p.1 k)}))
        ∩ {p : (Fin n → V) × simplexSet n |
            -inner ℝ (-∑ i, p.2.1 i • p.1 i) (p.1 j) = ‖-∑ i, p.2.1 i • p.1 i‖ ^ 2}) := by
    refine ((isClosed_eq ?_ continuous_const).inter
      (isClosed_iInter fun k => isClosed_le ?_ ?_)).inter (isClosed_eq ?_ ?_)
    · exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    · exact hm.norm.pow 2
    · exact (hm.inner ((continuous_apply k).comp continuous_fst)).neg
    · exact (hm.inner ((continuous_apply j).comp continuous_fst)).neg
    · exact hm.norm.pow 2
  have himg := isClosedMap_fst_of_compactSpace _ hC
  convert himg using 1
  ext z
  constructor
  · intro hz
    obtain ⟨β, hβ, hs, hj, ha, hb⟩ := hz
    exact ⟨(z, ⟨β, And.intro hβ hs⟩), ⟨⟨hj, Set.mem_iInter.mpr ha⟩, hb⟩, rfl⟩
  · rintro ⟨⟨z', β⟩, ⟨⟨hj, ha⟩, hb⟩, rfl⟩
    show IsBad z' j
    unfold IsBad
    exact ⟨β.1, β.2.1, β.2.2, hj, Set.mem_iInter.mp ha, hb⟩

/-- **`{z | Separable z}` is open.** -/
theorem isOpen_setOf_separable : IsOpen {z : Fin n → V | Separable z} := by
  have h : {z : Fin n → V | Separable z}
      = ⋃ u : V, ⋂ i : Fin n, {z : Fin n → V | inner ℝ u (z i) < 0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact isOpen_iUnion fun u => isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_const.inner (continuous_apply i)) continuous_const

/-- **The exceptional set at `j`, among separable datasets, is measurable.** -/
theorem measurableSet_bad_separable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (j : Fin n) : MeasurableSet {z : Fin n → V | IsBad z j ∧ Separable z} :=
  (isClosed_setOf_isBad j).measurableSet.inter isOpen_setOf_separable.measurableSet

end ImplicitBias
