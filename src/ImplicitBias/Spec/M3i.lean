/-
# M3i specification: explicit rates for the margin and the direction (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3i_0` … `M3i_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3i/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3i.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Setting: exactly that of M3a and M3c.0. Exponential loss, gradient descent `w t = gdExp z η t`
from `0`, `‖z i‖ ≤ 1`, separable data, `0 < η ≤ 1`, `γ` the maximal margin, `u₀` the
max-margin direction. This file adds no definitions.

M3a.3 says that the direction `w t / ‖w t‖` converges to `u₀`. M3i says how fast, with every
constant written out. Write `C = γ² log n + 3 η` and `ℓ t = log (1 + (η γ² / 4) t)`.

* M3i.0: `γ² (γ ‖w t‖ - margin z (w t)) ≤ C`: the margin of the iterate is within a constant
  of the best possible `γ ‖w t‖`;
* M3i.1: `ℓ t ≤ ‖w t‖`: the norm grows at least logarithmically;
* M3i.2: `γ³ · ℓ t · ‖w t / ‖w t‖ - u₀‖² ≤ 4 C` for `t ≥ 1`;
* M3i.3: `γ² · ℓ t · (γ - margin z (w t / ‖w t‖)) ≤ C` for `t ≥ 1`.

Design choices (to avoid junk-value traps):
* every bound is a product, with no division by `γ`, by `‖w t‖` or by `ℓ t`;
* `ℓ t` is the logarithm of a number that is at least `1`, so it is nonnegative and no junk
  value of `Real.log` enters;
* the direction `(‖w t‖)⁻¹ • w t` appears only for `t ≥ 1`, where `w t ≠ 0` by M3a.3;
* every statement carries `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3i does NOT give:
* exponential loss only, started at `0`, `‖z i‖ ≤ 1`, `0 < η ≤ 1` (the setting in which M3c.0
  gives the `1/t` rate for the loss);
* M3i.3 is a rate `O(1 / log t)` for the margin gap of the normalised iterate;
* M3i.2 bounds the SQUARE of the distance to `u₀` by `O(1 / log t)`, so the distance itself
  is `O(1 / √(log t))`. This is weaker than the rate `O(1 / log t)` for the direction in
  Soudry et al. (2018), Theorem 5. That rate needs their finer description
  `w t = ŵ log t + ρ t` with `ρ` bounded, which is not formalised here;
* no lower bounds: nothing here says the rates cannot be improved.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3i.0 (margin of the iterates)** `γ² (γ ‖w t‖ - margin z (w t)) ≤ γ² log n + 3 η`. -/
def M3i_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ,
      margin z u₀ ^ 2 * (margin z u₀ * ‖gdExp z η t‖ - margin z (gdExp z η t))
        ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η

/-- **M3i.1 (growth of the norm)** `log (1 + (η γ² / 4) t) ≤ ‖w t‖`. -/
def M3i_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ,
      Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) ≤ ‖gdExp z η t‖

/-- **M3i.2 (rate for the direction)** For `t ≥ 1`:
`γ³ · log (1 + (η γ² / 4) t) · ‖w t / ‖w t‖ - u₀‖² ≤ 4 (γ² log n + 3 η)`. -/
def M3i_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ, 1 ≤ t →
      margin z u₀ ^ 3 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
          * ‖(‖gdExp z η t‖)⁻¹ • gdExp z η t - u₀‖ ^ 2
        ≤ 4 * (margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η)

/-- **M3i.3 (rate for the margin gap)** For `t ≥ 1`:
`γ² · log (1 + (η γ² / 4) t) · (γ - margin z (w t / ‖w t‖)) ≤ γ² log n + 3 η`. -/
def M3i_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ, 1 ≤ t →
      margin z u₀ ^ 2 * Real.log (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ))
          * (margin z u₀ - margin z ((‖gdExp z η t‖)⁻¹ • gdExp z η t))
        ≤ margin z u₀ ^ 2 * Real.log (n : ℝ) + 3 * η

end ImplicitBias
