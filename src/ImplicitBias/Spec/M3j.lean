/-
# M3j specification: the `1 / log t` direction rate with a dual certificate (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3j_0` … `M3j_2`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3j/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3j.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Setting: that of M3a and M3i. Exponential loss, gradient descent `w t = gdExp z η t` from `0`,
`‖z i‖ ≤ 1`, separable data, `0 < η ≤ 1`, `γ` the maximal margin, `u₀` the max-margin
direction. This file adds no definitions.

M3i.2 bounds the distance of the direction to `u₀` by `O(1 / √(log t))`. M3j improves this to
`O(1 / log t)` under an extra hypothesis on the data, a *dual certificate*: weights `α i ≥ 0`
with

    u₀ = -∑ i, α i • z i,        α i · (-⟪u₀, z i⟫ - γ) = 0  for all i,

(the weights live on samples at margin exactly `γ`, the support vectors), together with a
constant `κ > 0` such that

    κ ‖v‖ ≤ ∑ i, α i · |⟪v, z i⟫|        for all `v` orthogonal to `u₀`

(the weighted support vectors see every direction orthogonal to `u₀`).

* M3j.0: a certificate proves that a unit vector is a max-margin direction (so the hypothesis
  can be checked on concrete data without knowing `u₀` in advance);
* M3j.1: the iterates stay within a bounded distance of the ray through `u₀`:
  `κ γ² ‖w t - ⟪w t, u₀⟫ u₀‖ ≤ 2 (∑ α) (γ² log n + 3 η)`;
* M3j.2: for `t ≥ 1`,
  `κ γ² · log (1 + (η γ² / 4) t) · ‖w t / ‖w t‖ - u₀‖ ≤ 4 (∑ α) (γ² log n + 3 η)`.

Design choices (to avoid junk-value traps):
* the certificate is written out as hypotheses; the weights and `κ` are quantified, and the
  bounds contain them explicitly;
* every bound is a product, with no division;
* the direction `(‖w t‖)⁻¹ • w t` appears only for `t ≥ 1`, where `w t ≠ 0` by M3a.3;
* statements about gradient descent carry `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3j does NOT give:
* exponential loss only, started at `0`, `‖z i‖ ≤ 1`, `0 < η ≤ 1`;
* the hypothesis is a real restriction. Weights with the first two properties exist for all
  separable data (SVM duality), but that is NOT proved here, and the third property (`κ > 0`)
  fails when the support vectors with positive weight do not see some direction orthogonal to
  `u₀`. Soudry et al. (2018) need less, as we read them: their bounded-remainder result holds
  for almost all datasets, without such a condition;
* M3j.1 says the component of `w t` orthogonal to `u₀` is bounded. It does not identify the
  coefficient of `log t` along `u₀`, nor the limit of the remainder: it is not the description
  `w t = ŵ log t + ρ t` of the paper, only the boundedness of the orthogonal part;
* no lower bounds.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3j.0 (a certificate proves max-margin)** A unit vector `u₀` with weights `α i ≥ 0` such
that `u₀ = -∑ α i • z i` and `α i (-⟪u₀, z i⟫ - margin z u₀) = 0` is a max-margin direction. -/
def M3j_0 (z : Fin n → V) : Prop :=
  ∀ (u₀ : V) (α : Fin n → ℝ), ‖u₀‖ = 1 → (∀ i, 0 ≤ α i) → u₀ = -∑ i, α i • z i →
    (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) → IsMaxMarginDir z u₀

/-- **M3j.1 (bounded distance to the ray)** With a dual certificate `α` and constant `κ > 0`:
`κ γ² ‖w t - ⟪w t, u₀⟫ u₀‖ ≤ 2 (∑ α) (γ² log n + 3 η)` for every `t`. -/
def M3j_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ (α : Fin n → ℝ) (κ : ℝ), 0 < κ → (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ v : V, ⟪v, u₀⟫ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|) →
          ∀ t : ℕ,
            κ * margin z u₀ ^ 2 * ‖gdExp z η t - ⟪gdExp z η t, u₀⟫ • u₀‖
              ≤ 2 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)

/-- **M3j.2 (rate `1 / log t` for the direction)** Under the hypotheses of M3j.1, for `t ≥ 1`:
`κ γ² · log (1 + (η γ² / 4) t) · ‖w t / ‖w t‖ - u₀‖ ≤ 4 (∑ α) (γ² log n + 3 η)`. -/
def M3j_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ (α : Fin n → ℝ) (κ : ℝ), 0 < κ → (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ v : V, ⟪v, u₀⟫ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|) →
          ∀ t : ℕ, 1 ≤ t →
            κ * margin z u₀ ^ 2 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
                * ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀‖
              ≤ 4 * (∑ i, α i) * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)

end ImplicitBias
