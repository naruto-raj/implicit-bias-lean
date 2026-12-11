/-
# M3o specification: the hypothesis of M3m and M3n holds for almost every dataset (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3o_0` … `M3o_2`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3o/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3o.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`; support vectors are those of `ImplicitBias/Spec/M3m.lean`;
gradient descent from an arbitrary starting point is that of `ImplicitBias/Spec/M3c.lean`.
This file adds no definitions.

M3m.3 and M3n.3 to M3n.6 prove `w t = ŵ log t + ρ t` with `ρ` bounded under a hypothesis:
some dual certificate of the max-margin direction is positive on every support vector. M3o
states that this hypothesis holds for almost every dataset.

"Almost every" refers to Lebesgue measure on the space `Fin n → V` of datasets of `n` signed
samples in a finite-dimensional real inner product space `V`. The measure is Mathlib's
`volume`: the product over the `n` samples of the `volume` of `V`, which is the Lebesgue
measure normalised by an orthonormal basis.

Statements:
* M3o.0: for almost every dataset `z`: if `z` is separable, then every dual certificate of
  the max-margin direction is positive on every support vector. (With M3k.0, a certificate
  exists, so the hypothesis of M3m.3 and M3n.3 holds.)
* M3o.1: for almost every dataset `z` with `‖z i‖ ≤ 1` that is separable: for gradient
  descent on the logistic loss from any `w₀` with any step `η > 0` such that `η · L < 8`
  (`L` as in M3f), there is `D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`.
* M3o.2: the same for the exponential loss, from any `w₀` with `η · R(w₀) ≤ 1`.

Design choices (to avoid junk-value traps):
* the exceptional set is not named or described: the statements are of the form
  `∀ᵐ z, P z`, which says that the set of datasets where `P` fails has measure zero. That set
  depends only on `z`: all other quantities (`u₀`, `α`, `L`, `w₀`, `η`) are quantified inside;
* the norm bound and separability are hypotheses inside `∀ᵐ`, not a restriction of the
  measure, so no conditional or normalised measure appears. The set of separable datasets
  with `‖z i‖ ≤ 1` has positive measure when `V ≠ 0`, so the statements are not vacuous
  (this remark is not a formal statement of this file);
* `[MeasurableSpace V] [BorelSpace V]` are explicit: the measure is the one attached to the
  Borel sets of `V`;
* M3o.0 is stated for every certificate, which is stronger than "some certificate" and
  avoids a choice of certificate.

Scope, and what M3o does NOT give:
* the datasets are the signed samples `z i = -(y i) • x i`. For fixed labels the map from
  `x` to `z` flips signs of some samples and preserves Lebesgue measure, so the statements
  also hold for almost every `x`, for every labelling; this translation is not formalised;
* as we read Soudry et al. (2018), Lemma 12, the paper shows more for almost all datasets:
  at most `d` support vectors, linearly independent, and unique dual variables. None of
  that is stated here; only the positivity that M3m and M3n need;
* nothing about datasets in the exceptional set (the `O(log log t)` case), and nothing about
  the limit of `ρ t`;
* the loss classes and step sizes are those of M3n.4 and M3n.6; no general tail exponent.
-/
import ImplicitBias.Spec.M3n
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace ImplicitBias

/-- **M3o.0 (positive dual weights for almost every dataset)** For almost every dataset `z`
of `n` samples in `V`: if `z` is separable, every dual certificate of the max-margin
direction is positive on every support vector. -/
def M3o_0 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) [NeZero n] : Prop :=
  ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
    Separable z → ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        ∀ i, IsSupportVector z u₀ i → 0 < α i

/-- **M3o.1 (logistic loss: bounded remainder for almost every dataset)** For almost every
dataset `z`: if `‖z i‖ ≤ 1` and `z` is separable, then for every `L` with
`(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, every `w₀` and every step `η > 0` with `η · L < 8`,
there is `D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`, for gradient descent on the
logistic loss. -/
def M3o_1 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) [NeZero n] : Prop :=
  ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
    (∀ i, ‖z i‖ ≤ 1) → Separable z →
      ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
        ∀ (w₀ : V) (η : ℝ), 0 < η → η * L < 8 →
          ∀ u₀ : V, IsMaxMarginDir z u₀ →
            ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
              ‖margin z u₀ • gdLogisticFrom z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3o.2 (exponential loss: bounded remainder for almost every dataset)** For almost
every dataset `z`: if `‖z i‖ ≤ 1` and `z` is separable, then for every `w₀` and every step
`η > 0` with `η · R(w₀) ≤ 1`, there is `D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`,
for gradient descent on the exponential loss. -/
def M3o_2 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) [NeZero n] : Prop :=
  ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
    (∀ i, ‖z i‖ ≤ 1) → Separable z →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * expLoss z w₀ ≤ 1 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
            ‖margin z u₀ • gdExpFrom z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

end ImplicitBias
