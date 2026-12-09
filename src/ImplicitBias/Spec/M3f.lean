/-
# M3f specification: the sharp step-size condition for the logistic loss (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3f_0` … `M3f_2`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3f/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3f.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability, the max-margin direction, the logistic loss and
gradient descent from an arbitrary `w₀` are those of `ImplicitBias/Spec/M3a.lean`,
`ImplicitBias/Spec/M3b.lean` and `ImplicitBias/Spec/M3c.lean`.

M3e proves convergence for the logistic loss when `η B² < 8`, where `B` bounds the norms of
the data. M3f replaces `B²` by any constant `L` with

    (1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²        for all `v`.

The smallest such `L` is the largest eigenvalue of `(1/n) ∑ᵢ z i (z i)ᵀ`, that is
`σ_max(Z)² / n` for the data matrix `Z`; this file does not define or use that number, it
only quantifies over all valid `L`. `L = B²` is always valid (M3f.2), so M3f.0 and M3f.1
contain M3e.2 and M3e.3.

Design choices (to avoid junk-value traps):
* the step-size condition is the product `η * L < 8`;
* `L` is not assumed positive: on separable data the left side above is positive for a
  separating `v`, so any valid `L` is positive;
* as in M3c, the iterates are nonzero from some step on, and the direction
  `(‖w t‖)⁻¹ • w t` is only meaningful at such steps;
* every statement about convergence carries `[FiniteDimensional ℝ V]` explicitly.

Scope: logistic loss, constant step, all separable data, any starting point. No rate for the
direction, and no `ŵ log t + ρ(t)` description. Still a special case of Soudry et al. (2018),
Theorem 3 (one loss).
-/
import ImplicitBias.Spec.M3c

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3f.0** On separable data, if `(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, then from any
`w₀` and with a step `η > 0` satisfying `η · L < 8`, the logistic loss along gradient descent
tends to zero. -/
def M3f_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * L < 8 →
      Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3f.1** Under the hypotheses of M3f.0, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3f_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * L < 8 →
      ∀ u₀ : V, IsMaxMarginDir z u₀ →
        (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
          Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
            atTop (𝓝 u₀)

/-- **M3f.2** If `‖z i‖ ≤ B` for all `i`, then `L = B²` is valid:
`(1/n) ∑ᵢ ⟪v, z i⟫² ≤ B² ‖v‖²` for all `v`. -/
def M3f_2 (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → ∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ B ^ 2 * ‖v‖ ^ 2

end ImplicitBias
