/-
# M3b specification: max-margin implicit bias for the logistic loss (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3b_0` … `M3b_2`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3b/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3b.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean` (`z i = -(y i) • x i`, `margin`, `Separable`, `IsMaxMarginDir`);
existence and uniqueness of the max-margin direction is M3a.1 and is not restated.
With that convention the logistic loss of sample `i` is `log (1 + exp ⟪w, z i⟫)`.

Design choices (to avoid junk-value traps):
* `1 + exp s > 0` always, so neither `Real.log` nor the division in the gradient is ever
  evaluated at a junk point;
* `n ≠ 0` is a hypothesis (`NeZero n`), so `(n : ℝ)⁻¹` is a genuine average;
* the direction `(‖w t‖)⁻¹ • w t` is only meaningful when `w t ≠ 0`; that is a separate
  conclusion of the main theorem;
* every statement carries `[FiniteDimensional ℝ V]` explicitly, as in M3a.

Scope: logistic loss, `w 0 = 0`, constant step `0 < η ≤ 1`, `‖z i‖ ≤ 1`, all separable
data, no rate. This is a special case of Soudry et al. (2018), Theorem 3: one loss, one
starting point, a restricted step size, and no rate.
-/
import ImplicitBias.Spec.M3a

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Logistic loss `(1/n) ∑ log (1 + exp ⟪w, z i⟫)`. -/
noncomputable def logisticLoss (z : Fin n → V) (w : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.log (1 + Real.exp ⟪w, z i⟫)

/-- The gradient of the logistic loss, written out:
`(1/n) ∑ (exp ⟪w, z i⟫ / (1 + exp ⟪w, z i⟫)) • z i`. -/
noncomputable def gradLogisticLoss (z : Fin n → V) (w : V) : V :=
  (n : ℝ)⁻¹ • ∑ i, (Real.exp ⟪w, z i⟫ / (1 + Real.exp ⟪w, z i⟫)) • z i

/-- Gradient descent on the logistic loss from `0` with constant step `η`. -/
noncomputable def gdLogistic (z : Fin n → V) (η : ℝ) : ℕ → V
  | 0 => 0
  | t + 1 => gdLogistic z η t - η • gradLogisticLoss z (gdLogistic z η t)

/-- **M3b.0** `gradLogisticLoss` really is the gradient of `logisticLoss`. -/
def M3b_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ w : V, HasGradientAt (logisticLoss z) (gradLogisticLoss z w) w

/-- **M3b.1** On separable data with `‖z i‖ ≤ 1`, the logistic loss along gradient descent
tends to zero. -/
def M3b_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Tendsto (fun t => logisticLoss z (gdLogistic z η t)) atTop (𝓝 0)

/-- **M3b.2 (main theorem)** On separable data with `‖z i‖ ≤ 1`, gradient descent on the
logistic loss from `0` with constant step `0 < η ≤ 1` never returns to `0` after the
first step, and its direction converges to the max-margin direction. -/
def M3b_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      (∀ t, 1 ≤ t → gdLogistic z η t ≠ 0) ∧
        Tendsto (fun t => (‖gdLogistic z η t‖)⁻¹ • gdLogistic z η t) atTop (𝓝 u₀)

end ImplicitBias
