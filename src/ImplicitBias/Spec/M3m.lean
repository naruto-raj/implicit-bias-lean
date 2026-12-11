/-
# M3m specification: bounded remainder under positive dual weights (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3m_0` … `M3m_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3m/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3m.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Setting: that of M3a, M3i, M3j and M3l. Exponential loss, gradient descent
`w t = gdExp z η t` from `0`, `‖z i‖ ≤ 1`, separable data, `0 < η ≤ 1`, `u₀` the max-margin
direction and `γ = margin z u₀`.

M3l.3 proves `w t = ŵ log t + ρ t` with `ρ` bounded under the hypothesis of M3j: a constant
`κ > 0` with `κ ‖v‖ ≤ ∑ α i |⟪v, z i⟫|` for every `v` orthogonal to `u₀` in the whole space.
M3m replaces that hypothesis by one about the dual weights only:

    every support vector has a strictly positive weight,

where sample `i` is a support vector if `-⟪u₀, z i⟫ = γ` and `α` is a dual certificate as in
M3j and M3k (`α i ≥ 0`, `u₀ = -∑ α i • z i`, `α i (-⟪u₀, z i⟫ - γ) = 0`). The support vectors
need not span the data, and they need not be linearly independent.

New definitions (three, all elementary):
* `IsSupportVector z u₀ i`: `-⟪u₀, z i⟫ = margin z u₀`;
* `InSupportSpan z u₀ p`: `p` is a linear combination of support vectors;
* `OrthToSupport z u₀ q`: `q` is orthogonal to every support vector.

Statements:
* M3m.0: positive weights on the support vectors give a constant `κ > 0` with
  `κ ‖v‖ ≤ ∑ α i |⟪v, z i⟫|` for every `v` in the span of the support vectors;
* M3m.1 (analogue of M3j.1): with such a `κ`, if `w t - ⟪w t, u₀⟫ u₀ = p + q` with `p` in the
  span of the support vectors and `q` orthogonal to them, then
  `κ γ² ‖p‖ ≤ 2 (∑ α) (γ² log n + 3 η)`;
* M3m.2: for all separable data, the part of `w t` orthogonal to the support vectors stays
  bounded: there is `D` with `‖q‖ ≤ D` whenever `w t = p + q` as above;
* M3m.3 (analogue of M3l.3): if some dual certificate is positive on every support vector,
  there is `D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`.

Design choices (to avoid junk-value traps):
* the span of the support vectors is written with explicit coefficients, and the
  decomposition `p + q` is quantified, so no projection operator appears in a statement;
* M3m.2 and M3m.3 assert the existence of a bound `D` that does not depend on `t`. This is
  the first place in the repository where a constant is not explicit: the proof of M3m.2 sums
  a convergent series, and an explicit value would be long and of no use. `D` may depend on
  the data, on `η` and on `u₀`, but the order of quantifiers makes it independent of `t`;
* `log t` appears only for `t ≥ 1`;
* statements about gradient descent, and M3m.0 (which uses compactness), carry
  `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3m does NOT give:
* exponential loss only, started at `0`, `‖z i‖ ≤ 1`, `0 < η ≤ 1`;
* the remainder is bounded; nothing is said about its limit (the paper's Theorem 4);
* the hypothesis of M3m.3 can fail: there are separable datasets in which, for every dual
  certificate, some support vector has weight zero. As we read Soudry et al. (2018), this
  happens only for a set of datasets of measure zero, and then `‖ρ t‖ = O(log log t)`.
  Neither of those two facts is stated here;
* nothing is proved about how many datasets satisfy the hypothesis.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Sample `i` is a support vector for the direction `u₀`: it lies exactly at the margin. -/
def IsSupportVector (z : Fin n → V) (u₀ : V) (i : Fin n) : Prop :=
  -⟪u₀, z i⟫ = margin z u₀

/-- `p` is a linear combination of the support vectors (coefficients vanish elsewhere). -/
def InSupportSpan (z : Fin n → V) (u₀ : V) (p : V) : Prop :=
  ∃ c : Fin n → ℝ, (∀ i, ¬ IsSupportVector z u₀ i → c i = 0) ∧ p = ∑ i, c i • z i

/-- `q` is orthogonal to every support vector. -/
def OrthToSupport (z : Fin n → V) (u₀ : V) (q : V) : Prop :=
  ∀ i, IsSupportVector z u₀ i → ⟪q, z i⟫ = 0

/-- **M3m.0 (positive weights give `κ` on the span of the support vectors)** If `α i ≥ 0` for
all `i` and `α i > 0` on every support vector, there is `κ > 0` with
`κ ‖v‖ ≤ ∑ α i |⟪v, z i⟫|` for every `v` in the span of the support vectors. -/
def M3m_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (u₀ : V) (α : Fin n → ℝ), (∀ i, 0 ≤ α i) → (∀ i, IsSupportVector z u₀ i → 0 < α i) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ v : V, InSupportSpan z u₀ v → κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|

/-- **M3m.1 (the part inside the span of the support vectors, orthogonal to `u₀`)** With a
dual certificate `α` and `κ > 0` valid on the span of the support vectors: if
`w t - ⟪w t, u₀⟫ u₀ = p + q` with `p` in that span and `q` orthogonal to the support vectors,
then `κ γ² ‖p‖ ≤ 2 (∑ α) (γ² log n + 3 η)`. -/
def M3m_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ (α : Fin n → ℝ) (κ : ℝ), 0 < κ → (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ v : V, InSupportSpan z u₀ v → κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|) →
          ∀ (t : ℕ) (p q : V), InSupportSpan z u₀ p → OrthToSupport z u₀ q →
            gdExp z η t - ⟪gdExp z η t, u₀⟫ • u₀ = p + q →
              κ * margin z u₀ ^ 2 * ‖p‖
                ≤ 2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)

/-- **M3m.2 (the part orthogonal to the support vectors is bounded)** For all separable
data: there is `D` such that `‖q‖ ≤ D` whenever `w t = p + q` with `p` in the span of the
support vectors and `q` orthogonal to them. -/
def M3m_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      ∃ D : ℝ, ∀ (t : ℕ) (p q : V), InSupportSpan z u₀ p → OrthToSupport z u₀ q →
        gdExp z η t = p + q → ‖q‖ ≤ D

/-- **M3m.3 (`w t = ŵ log t + ρ t` with `ρ` bounded, under positive dual weights)** If a
dual certificate `α` is positive on every support vector, there is `D` with
`‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`. -/
def M3m_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ i, IsSupportVector z u₀ i → 0 < α i) →
          ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
            ‖margin z u₀ • gdExp z η t - Real.log (t : ℝ) • u₀‖ ≤ D

end ImplicitBias
