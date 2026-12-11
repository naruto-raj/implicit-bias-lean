# M3o: paper plan (DRAFT, for review before any proof work)

Statements: `src/ImplicitBias/Spec/M3o.lean` (draft). Nothing here is proved in Lean yet.

The owner's instruction for this milestone: show that the non-degeneracy hypothesis of M3m
holds for almost every dataset (Lebesgue measure); if Mathlib lacks pieces, say so and stop
at the plan.

**Finding: Mathlib (v4.36.0, checked in the local clone) has the pieces that are needed.**
They are listed in section 3. The proof below avoids determinants, linear independence and
Carathéodory's theorem, which is what makes it short. Proof work has not started.

Statements about the paper are "as we read it", from the automated reading of arXiv
1710.10345 (Theorem 3, Lemma 12); not line by line.

## 1. Statements

* **M3o.0** For almost every `z : Fin n → V`: if `z` is separable, every dual certificate of
  the max-margin direction is positive on every support vector.
* **M3o.1**, **M3o.2** For almost every `z`: the bounded remainder of M3n.4 (logistic loss,
  `η L < 8`) and of M3n.6 (exponential loss, `η R(w₀) ≤ 1`), with no hypothesis on
  certificates left.

Comparison with the paper: Theorem 3 says the remainder is bounded "for almost all datasets";
Lemma 12 shows, for almost all datasets, at most `d` support vectors, linearly independent,
with unique nonzero dual variables. M3o proves only the part we use (nonzero dual variables
on support vectors) and does not prove the other properties.

## 2. Proof of M3o.0

Fix `j : Fin n`. Let `N_j` be the set of datasets `z` for which there is `β` in the standard
simplex of `Fin n → ℝ` with `β j = 0` such that, with `m = -∑ β k • z k`,

    (a)  ‖m‖² ≤ -⟪m, z k⟫   for every `k`,        (b)  -⟪m, z j⟫ = ‖m‖².

**Step 1 (the bad datasets lie in `⋃_j N_j`).** Let `z` be separable, `u₀` its max-margin
direction, `γ > 0` its margin, `α` a dual certificate, and `j` a support vector with
`α j = 0`. Put `β k = γ α k`. Then `β ≥ 0`, `∑ β = 1` (M3k.1), `β j = 0`, and
`m = -∑ β k • z k = γ u₀`, so `‖m‖² = γ²`. (a) is `γ ≤ -⟪u₀, z k⟫` times `γ` (`margin_le`);
(b) is `-⟪u₀, z j⟫ = γ` times `γ` (`j` is a support vector). So `z ∈ N_j`.

**Step 2 (`N_j` is closed).** The conditions are closed conditions on the pair `(z, β)`
(continuous functions), and the simplex is compact, so the projection to `z` is closed
(`IsCompact` projection lemma: `isClosedMap_snd_of_compactSpace` or
`IsCompact.isClosed_image`-style argument). The set of separable datasets is open: it is the
union over `u` of the open sets `{z | ∀ i, ⟪u, z i⟫ < 0}`. So `N_j ∩ {separable}` is
measurable.

**Step 3 (slices).** Fix all samples except `z j`. Claim: the set of `x : V` such that the
dataset with `z j = x` lies in `N_j ∩ {separable}` is contained in one affine hyperplane
`{x | ⟪m₀, x⟫ = -‖m₀‖²}` with `m₀ ≠ 0`.
If the slice is empty there is nothing to prove. Otherwise take one point of it, with
witness `β₀` and `m₀`. Because `β j = 0`, `m` only involves the fixed samples. For any other
point of the slice, with witness `β`, `m`: by (a) for the fixed samples and convexity,
`⟪m, m₀⟫ ≥ ‖m‖²` and `⟪m₀, m⟫ ≥ ‖m₀‖²`, so `‖m - m₀‖² ≤ 0` and `m = m₀`; then (b) says
`⟪m₀, x⟫ = -‖m₀‖²`. Finally `m₀ ≠ 0`: the dataset is separable, so some `u` has
`⟪u, z k⟫ < 0` for all `k`, hence `⟪u, m₀⟫ = -∑ β₀ k ⟪u, z k⟫ > 0`.

**Step 4 (a hyperplane is null).** `{x | ⟪m₀, x⟫ = c}` with `m₀ ≠ 0` is a strict affine
subspace of `V`; Mathlib: `MeasureTheory.Measure.addHaar_affineSubspace`, and `volume` on a
finite-dimensional inner product space is an additive Haar measure.

**Step 5 (Fubini).** `volume` on `Fin (k+1) → V` is the product of `volume` on `V` (sample
`j`) and `volume` on `Fin k → V` (the others): `volume_preserving_piFinSuccAbove`. For a
measurable set, measure zero follows from almost all slices having measure zero:
`Measure.measure_prod_null`. So each `N_j ∩ {separable}` is null, and so is the finite union.

**Step 6.** Outside that null set, Step 1 read backwards gives M3o.0.

**M3o.1 and M3o.2.** For `z` outside the null set of M3o.0 and separable, M3k.0 gives a
certificate, M3o.0 makes it positive on the support vectors, and M3n.4, M3n.6 apply.
(`Filter.Eventually.mono`.)

## 3. Mathlib pieces (all present)

| Need | Mathlib |
|---|---|
| Lebesgue measure on `V` | `measureSpaceOfInnerProductSpace`, an `IsAddHaarMeasure` |
| product measure on `Fin n → V` | `MeasureSpace.pi` |
| split off one coordinate | `MeasurableEquiv.piFinSuccAbove`, `volume_preserving_piFinSuccAbove` |
| null set from null slices | `Measure.measure_prod_null` (needs measurability: Step 2) |
| hyperplane is null | `Measure.addHaar_affineSubspace` (or `addHaar_submodule` and a translation) |
| compact simplex | `isCompact_stdSimplex` |

Not in Mathlib and not needed with this route: "the zero set of a nonzero polynomial in
several variables is Lebesgue-null". I did not find it; the first route I considered
(determinants of Gram matrices) would have needed it.

## 4. Risks

* This is the first use of measure theory in the repository. The steps are standard, but I
  have no local Lean, so expect several failed builds on the Fubini step (Step 5: the
  coordinate split, the order of the two factors, and transporting the null set through the
  measurable equivalence). I estimate five to seven proposals.
* `n = k + 1` is needed for the coordinate split; `NeZero n` gives it.
* If `V = 0` there is no separable dataset and the statements hold trivially; the proof
  does not treat that case separately, because Step 3 produces `m₀ ≠ 0`, which is
  impossible there.

## 5. Questions for the owner

1. M3o.0 is stated for every certificate (stronger than "some"). Is that the form wanted?
2. M3o.1 and M3o.2 restate M3n.4 and M3n.6 for almost every dataset. Should M3n.5 (smooth
   losses in the class) be included too, or are two headline statements enough?
3. The translation from "almost every signed dataset `z`" to "almost every `x`, for every
   labelling" is explained in the Spec header and not formalised. Acceptable?
