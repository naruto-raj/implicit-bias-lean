/-
# M3e specification: wider step sizes for the logistic loss (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3e_0` … `M3e_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3e/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3e.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability, the max-margin direction, the logistic loss and
gradient descent from an arbitrary `w₀` are those of `ImplicitBias/Spec/M3a.lean`,
`ImplicitBias/Spec/M3b.lean` and `ImplicitBias/Spec/M3c.lean`.

M3d proves convergence for the logistic loss when `η B² ≤ 1`, where `‖z i‖ ≤ B`. M3e proves
it under either of two weaker conditions on the step size:

* **small starting loss** (M3e.0, M3e.1): `η · B² · R(w₀) ≤ 1`, the condition M3d uses for the
  exponential loss. There is no other bound on `η`;
* **the smoothness range** (M3e.2, M3e.3): `η · B² < 8`. The averaged logistic loss has
  curvature at most `B² / 4`, so this is the classical condition `η < 2 / (curvature bound)`.

Since `η B² ≤ 1` implies `η B² < 8`, M3e.2 and M3e.3 contain M3d.2 and M3d.3.

Design choices (to avoid junk-value traps):
* the step-size conditions are products (`η * B ^ 2 < 8`), not `η < 8 / B ^ 2`;
* `B` is not assumed positive (separable data with `‖z i‖ ≤ B` force `B > 0`);
* as in M3c, the iterates are nonzero from some step on, and the direction
  `(‖w t‖)⁻¹ • w t` is only meaningful at such steps;
* every statement carries `[FiniteDimensional ℝ V]` explicitly.

Scope: logistic loss, constant step, all separable data, any starting point, any norm bound.
No rate for the direction, and no `ŵ log t + ρ(t)` description. Still a special case of
Soudry et al. (2018), Theorem 3 (one loss).
-/
import ImplicitBias.Spec.M3c

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3e.0** On separable data with `‖z i‖ ≤ B`, from any `w₀` and with a step `η > 0`
satisfying `η · B² · R(w₀) ≤ 1`, the logistic loss along gradient descent tends to zero. -/
def M3e_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 * logisticLoss z w₀ ≤ 1 →
      Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3e.1** Under the hypotheses of M3e.0, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3e_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 * logisticLoss z w₀ ≤ 1 →
      ∀ u₀ : V, IsMaxMarginDir z u₀ →
        (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
          Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
            atTop (𝓝 u₀)

/-- **M3e.2** On separable data with `‖z i‖ ≤ B`, from any `w₀` and with a step `η > 0`
satisfying `η · B² < 8`, the logistic loss along gradient descent tends to zero. -/
def M3e_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 < 8 →
      Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3e.3** Under the hypotheses of M3e.2, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3e_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ B : ℝ, (∀ i, ‖z i‖ ≤ B) → Separable z →
    ∀ (w₀ : V) (η : ℝ), 0 < η → η * B ^ 2 < 8 →
      ∀ u₀ : V, IsMaxMarginDir z u₀ →
        (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
          Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
            atTop (𝓝 u₀)

end ImplicitBias
