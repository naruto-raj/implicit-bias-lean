/-
# M3k specification: existence of the dual certificate (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3k_0`, `M3k_1`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3k/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3k.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`. This file adds no definitions.

M3j assumes a *dual certificate* for the max-margin direction `u₀`: weights `α i ≥ 0` with

    u₀ = -∑ i, α i • z i,        α i · (-⟪u₀, z i⟫ - γ) = 0  for all i,

where `γ = margin z u₀`. M3k says that such weights always exist on separable data
(M3k.0; this is duality for the hard-margin SVM problem), and that they always sum to `1 / γ`
(M3k.1, stated as the product `(∑ α) · γ = 1`).

Design choices (to avoid junk-value traps):
* the conclusion of M3k.0 is exactly the first two hypotheses of M3j.1 and M3j.2, in the same
  form, so the two fit together without rewriting;
* M3k.0 does not need `[FiniteDimensional ℝ V]`: the max-margin direction is a hypothesis, not
  constructed, and the proof only uses a compact set of weights;
* M3k.1 is a product, with no division by the margin.

Scope, and what M3k does NOT give:
* existence only. The weights need not be unique, and nothing says that every sample at
  margin `γ` gets a positive weight;
* M3k does not remove the third hypothesis of M3j (the constant `κ > 0`): that condition
  refers to the weights, and it can fail. So M3j with M3k still needs `κ`;
* nothing about gradient descent: M3k is a statement about the data alone.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3k.0 (existence of the dual certificate)** On separable data, a max-margin direction
`u₀` is a nonnegative combination of the vectors `-z i`, with weights only on samples at
margin exactly `margin z u₀`. -/
def M3k_0 (z : Fin n → V) : Prop :=
  Separable z → ∀ u₀ : V, IsMaxMarginDir z u₀ →
    ∃ α : Fin n → ℝ, (∀ i, 0 ≤ α i) ∧ u₀ = -∑ i, α i • z i ∧
      ∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0

/-- **M3k.1 (the weights sum to `1 / γ`)** For a unit vector `u₀` and weights with
`u₀ = -∑ α i • z i` and `α i (-⟪u₀, z i⟫ - margin z u₀) = 0`: `(∑ α) · margin z u₀ = 1`. -/
def M3k_1 (z : Fin n → V) : Prop :=
  ∀ (u₀ : V) (α : Fin n → ℝ), ‖u₀‖ = 1 → u₀ = -∑ i, α i • z i →
    (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) → (∑ i, α i) * margin z u₀ = 1

end ImplicitBias
