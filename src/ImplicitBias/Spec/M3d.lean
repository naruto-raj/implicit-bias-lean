/-
# M3d specification: data of any size (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3d_0` … `M3d_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3d/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3d.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability, the max-margin direction, the two losses and gradient
descent from an arbitrary `w₀` are those of `ImplicitBias/Spec/M3a.lean`,
`ImplicitBias/Spec/M3b.lean` and `ImplicitBias/Spec/M3c.lean`.

M3a, M3b and M3c assume `‖z i‖ ≤ 1`. M3d replaces this by `‖z i‖ ≤ B` for an arbitrary bound
`B`, and scales the step-size condition accordingly: `η B² ≤ 1` for the logistic loss and
`η B² R(w₀) ≤ 1` for the exponential loss. With `B = 1` these are M3c.3 to M3c.6.

Design choices (to avoid junk-value traps):
* the step-size conditions are products (`η * B ^ 2 ≤ 1`), not `η ≤ 1 / B ^ 2`;
* `B` is not assumed positive: on separable data some `z i` is nonzero, so `‖z i‖ ≤ B`
  already forces `B > 0`;
* as in M3c, the iterates are nonzero from some step on, and the direction
  `(‖w t‖)⁻¹ • w t` is only meaningful at such steps;
* every statement carries `[FiniteDimensional ℝ V]` explicitly.

Scope: exponential and logistic loss, constant step, all separable data, any starting point,
no norm bound. The step size is still restricted: for the logistic loss `η B² ≤ 1`, where the
smoothness of the loss would allow `η B² < 8`. No rate for the direction, and no
`ŵ log t + ρ(t)` description. Still a special case of Soudry et al. (2018), Theorem 3.
-/
import ImplicitBias.Spec.M3c

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3d.0** On separable data with `‖z i‖ ≤ B`, from any `w₀` and with a step `η > 0`
satisfying `η · B² · R(w₀) ≤ 1`, the exponential loss along gradient descent tends to zero. -/
def M3d_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 * expLoss z w₀ ≤ 1 →
      Tendsto (fun t => expLoss z (gdExpFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3d.1** Under the hypotheses of M3d.0, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3d_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 * expLoss z w₀ ≤ 1 →
      ∀ u₀ : V, IsMaxMarginDir z u₀ →
        (∃ T : ℕ, ∀ t, T ≤ t → gdExpFrom z η w₀ t ≠ 0) ∧
          Tendsto (fun t => (‖gdExpFrom z η w₀ t‖)⁻¹ • gdExpFrom z η w₀ t) atTop (𝓝 u₀)

/-- **M3d.2** On separable data with `‖z i‖ ≤ B`, from any `w₀` and with a step `η > 0`
satisfying `η · B² ≤ 1`, the logistic loss along gradient descent tends to zero. -/
def M3d_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 ≤ 1 →
      Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3d.3** Under the hypotheses of M3d.2, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3d_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 ≤ 1 →
      ∀ u₀ : V, IsMaxMarginDir z u₀ →
        (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
          Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
            atTop (𝓝 u₀)

end ImplicitBias
