/-
# M3c specification: loss rates, and any starting point (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3c_0` … `M3c_6`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3c/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3c.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability, the max-margin direction and the two losses are those
of `ImplicitBias/Spec/M3a.lean` and `ImplicitBias/Spec/M3b.lean`.

Two additions to M3a and M3b:

* **Rates for the loss** (M3c.0, M3c.1), for gradient descent from `0` exactly as in M3a and
  M3b: `(1 + c t) R_t ≤ 1`, that is `R_t ≤ 1 / (1 + c t)`, with the constant `c` written out.
* **Any starting point** (M3c.2 to M3c.6): gradient descent from an arbitrary `w₀`.

Design choices (to avoid junk-value traps):
* the rates are stated as products, `(1 + c t) * R ≤ 1`, not as `R ≤ 1 / (1 + c t)`;
* for the exponential loss the step-size condition from `w₀` is `η * expLoss z w₀ ≤ 1`,
  again a product. At `w₀ = 0` the loss is `1`, so this is `η ≤ 1`, the condition of M3a;
* from an arbitrary `w₀` an early iterate can be `0`, so "`w t ≠ 0` for `t ≥ 1`" is replaced
  by "`w t ≠ 0` from some step on". The direction `(‖w t‖)⁻¹ • w t` is only meaningful at
  such steps; the limit statement concerns only large `t`, where it is;
* every statement carries `[FiniteDimensional ℝ V]` explicitly, as in M3a and M3b.

Scope: exponential and logistic loss, constant step, `‖z i‖ ≤ 1`, all separable data. A rate
for the loss only: no rate for the direction, and no `ŵ log t + ρ(t)` description. The step
size is still restricted (`η ≤ 1` for the logistic loss, `η * (starting loss) ≤ 1` for the
exponential loss). Still a special case of Soudry et al. (2018), Theorem 3.
-/
import ImplicitBias.Spec.M3b

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3c.0 (loss rate, exponential loss)** With `γ` the maximal margin and `w t` gradient
descent from `0` as in M3a: `(1 + (η γ² / 4) t) · R(w t) ≤ 1` for every `t`. -/
def M3c_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ,
      (1 + η * margin z u₀ ^ 2 / 4 * (t : ℝ)) * expLoss z (gdExp z η t) ≤ 1

/-- **M3c.1 (loss rate, logistic loss)** With `γ` the maximal margin and `w t` gradient
descent from `0` as in M3b: `(1 + (η γ² / (4 (1 + n)²)) t) · R(w t) ≤ 1` for every `t`. -/
def M3c_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ t : ℕ,
      (1 + η * margin z u₀ ^ 2 / 4 * ((1 + (n : ℝ))⁻¹) ^ 2 * (t : ℝ))
        * logisticLoss z (gdLogistic z η t) ≤ 1

/-- Gradient descent on the exponential loss from `w₀` with constant step `η`. -/
noncomputable def gdExpFrom (z : Fin n → V) (η : ℝ) (w₀ : V) : ℕ → V
  | 0 => w₀
  | t + 1 => gdExpFrom z η w₀ t - η • gradExpLoss z (gdExpFrom z η w₀ t)

/-- Gradient descent on the logistic loss from `w₀` with constant step `η`. -/
noncomputable def gdLogisticFrom (z : Fin n → V) (η : ℝ) (w₀ : V) : ℕ → V
  | 0 => w₀
  | t + 1 => gdLogisticFrom z η w₀ t - η • gradLogisticLoss z (gdLogisticFrom z η w₀ t)

/-- **M3c.2 (consistency)** Started at `0`, the new iterations are those of M3a and M3b. -/
def M3c_2 (z : Fin n → V) : Prop :=
  ∀ (η : ℝ) (t : ℕ),
    gdExpFrom z η 0 t = gdExp z η t ∧ gdLogisticFrom z η 0 t = gdLogistic z η t

/-- **M3c.3** On separable data with `‖z i‖ ≤ 1`, from any `w₀` and with a step `η > 0`
satisfying `η · R(w₀) ≤ 1`, the exponential loss along gradient descent tends to zero. -/
def M3c_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * expLoss z w₀ ≤ 1 →
    Tendsto (fun t => expLoss z (gdExpFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3c.4** Under the hypotheses of M3c.3, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3c_4 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * expLoss z w₀ ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      (∃ T : ℕ, ∀ t, T ≤ t → gdExpFrom z η w₀ t ≠ 0) ∧
        Tendsto (fun t => (‖gdExpFrom z η w₀ t‖)⁻¹ • gdExpFrom z η w₀ t) atTop (𝓝 u₀)

/-- **M3c.5** On separable data with `‖z i‖ ≤ 1`, from any `w₀` and with constant step
`0 < η ≤ 1`, the logistic loss along gradient descent tends to zero. -/
def M3c_5 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η ≤ 1 →
    Tendsto (fun t => logisticLoss z (gdLogisticFrom z η w₀ t)) atTop (𝓝 0)

/-- **M3c.6** Under the hypotheses of M3c.5, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3c_6 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      (∃ T : ℕ, ∀ t, T ≤ t → gdLogisticFrom z η w₀ t ≠ 0) ∧
        Tendsto (fun t => (‖gdLogisticFrom z η w₀ t‖)⁻¹ • gdLogisticFrom z η w₀ t)
          atTop (𝓝 u₀)

end ImplicitBias
