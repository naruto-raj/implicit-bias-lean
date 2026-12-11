/-
# M3l specification: `w t = ŵ log t + ρ t` with a bounded remainder (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3l_0` … `M3l_4`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3l/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3l.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Setting: that of M3a, M3i and M3j. Exponential loss, gradient descent `w t = gdExp z η t`
from `0`, `‖z i‖ ≤ 1`, separable data, `0 < η ≤ 1`, `u₀` the max-margin direction and
`γ = margin z u₀`. This file adds no definitions.

Write `ŵ = u₀ / γ` (by M3l.4 this is the hard-margin SVM solution) and

    B = γ² (log n + log 5 - log (η γ²)) + 3 η,        C = γ² log n + 3 η.

* M3l.0: a lower bound for the loss, `γ² ≤ 5 t · R (w t)` for `t ≥ 1`. With M3c.0 the loss is
  of exact order `1 / t`;
* M3l.1: the component along `u₀` is `log t / γ` up to a constant:
  `γ² |γ ⟪w t, u₀⟫ - log t| ≤ B` for `t ≥ 1`;
* M3l.2: the same for the norm, `γ² |γ ‖w t‖ - log t| ≤ B` for `t ≥ 1`;
* M3l.3: under the certificate hypotheses of M3j (weights `α`, constant `κ > 0`),
  `κ γ² ‖γ • w t - log t • u₀‖ ≤ κ B + 2 C` for `t ≥ 1`. Since
  `γ • w t - log t • u₀ = γ • (w t - log t • ŵ)`, this says `w t = ŵ log t + ρ t` with
  `‖ρ t‖ ≤ (κ B + 2 C) / (κ γ³)`;
* M3l.4: `ŵ = γ⁻¹ • u₀` satisfies `-⟪ŵ, z i⟫ ≥ 1` for all `i` and has the smallest norm
  among all vectors that do.

M3l.0, M3l.1, M3l.2 and M3l.4 need no hypothesis beyond separability. Only M3l.3 needs the
non-degeneracy condition, and it is explicit: the constant `κ` of M3j.

Design choices (to avoid junk-value traps):
* every bound is a product, with no division; `ŵ` does not appear in M3l.0 to M3l.3;
* `log t` appears only for `t ≥ 1`; `log (η γ²)` has a positive argument because `0 < η` is a
  hypothesis and `γ > 0` follows from separability (and `-log (η γ²) ≥ 0` since `η γ² ≤ 1`);
* M3l.4 uses `γ⁻¹` with `γ > 0` (separable data), so the inverse is a real inverse;
* statements about gradient descent carry `[FiniteDimensional ℝ V]` explicitly, as in M3i
  and M3j.

Scope, and what M3l does NOT give:
* exponential loss only, started at `0`, `‖z i‖ ≤ 1`, `0 < η ≤ 1`;
* the remainder is bounded, with an explicit bound. Nothing is said about its limit;
* the condition `κ > 0` of M3l.3 is the one of M3j: the weighted support vectors must see
  every direction of `V` orthogonal to `u₀`. As we read Soudry et al. (2018), their bounded
  remainder holds for almost all datasets under a weaker condition, and in general they have
  `‖ρ t‖ = O(log log t)`. Neither of those is stated here;
* the loss is the average over samples (the paper uses the sum); this only changes constants;
* no general tail exponent, no other losses, no multi-class.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3l.0 (the loss is at least of order `1 / t`)** For `t ≥ 1`: `γ² ≤ 5 t · R (w t)`. -/
def M3l_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ, 1 ≤ t →
      margin z u₀ ^ 2 ≤ 5 * (t : ℝ) * expLoss z (gdExp z η t)

/-- **M3l.1 (the component along `u₀` is `log t / γ` up to a constant)** For `t ≥ 1`:
`γ² |γ ⟪w t, u₀⟫ - log t| ≤ γ² (log n + log 5 - log (η γ²)) + 3 η`. -/
def M3l_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ, 1 ≤ t →
      margin z u₀ ^ 2 * |margin z u₀ * ⟪gdExp z η t, u₀⟫ - Real.log (t : ℝ)|
        ≤ margin z u₀ ^ 2
            * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η

/-- **M3l.2 (the norm is `log t / γ` up to a constant)** For `t ≥ 1`:
`γ² |γ ‖w t‖ - log t| ≤ γ² (log n + log 5 - log (η γ²)) + 3 η`. -/
def M3l_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ, 1 ≤ t →
      margin z u₀ ^ 2 * |margin z u₀ * ‖gdExp z η t‖ - Real.log (t : ℝ)|
        ≤ margin z u₀ ^ 2
            * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η

/-- **M3l.3 (`w t = ŵ log t + ρ t` with `ρ` bounded)** With a dual certificate `α` and
constant `κ > 0` as in M3j, for `t ≥ 1`:
`κ γ² ‖γ • w t - log t • u₀‖ ≤ κ (γ² (log n + log 5 - log (η γ²)) + 3 η) + 2 (γ² log n + 3 η)`. -/
def M3l_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ (α : Fin n → ℝ) (κ : ℝ), 0 < κ → (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ v : V, ⟪v, u₀⟫ = 0 → κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|) →
          ∀ t : ℕ, 1 ≤ t →
            κ * margin z u₀ ^ 2 * ‖margin z u₀ • gdExp z η t - Real.log (t : ℝ) • u₀‖
              ≤ κ * (margin z u₀ ^ 2
                    * (Real.log (n : ℝ) + Real.log 5 - Real.log (η * margin z u₀ ^ 2)) + 3 * η)
                + 2 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)

/-- **M3l.4 (`u₀ / γ` is the hard-margin SVM solution)** On separable data, `γ⁻¹ • u₀` has
`-⟪γ⁻¹ • u₀, z i⟫ ≥ 1` for every `i`, and it has the smallest norm among all such vectors. -/
def M3l_4 (z : Fin n → V) : Prop :=
  Separable z → ∀ u₀ : V, IsMaxMarginDir z u₀ →
    (∀ i, 1 ≤ -⟪(margin z u₀)⁻¹ • u₀, z i⟫) ∧
      ∀ w : V, (∀ i, 1 ≤ -⟪w, z i⟫) → ‖(margin z u₀)⁻¹ • u₀‖ ≤ ‖w‖

end ImplicitBias
