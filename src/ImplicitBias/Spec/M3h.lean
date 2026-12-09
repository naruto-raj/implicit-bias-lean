/-
# M3h specification: any starting point for smooth losses in the class (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3h_0` … `M3h_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3h/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3h.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`. The class `IsTailLoss`, the loss `genLoss` and the iteration
`gdGenFrom` are those of `ImplicitBias/Spec/M3g.lean`; this file adds no definitions.

M3g needs a starting point where the loss is already small. M3h removes that condition for
losses in the class that are also smooth on the whole line: for some `β ≥ 0`,

    φ (s + δ) ≤ φ s + φ' s · δ + (β / 2) · δ²        for all real `s`, `δ`.

Then from any `w₀`, with a step `η > 0` satisfying `η · β < 2`, the loss tends to zero
(M3h.0) and the direction converges to the max-margin direction (M3h.1). The logistic loss
is smooth with `β = 1/4` (M3h.2), and the smoothness condition is closed under sums (M3h.3).

Design choices (to avoid junk-value traps):
* smoothness is a hypothesis of the theorems, written out, not a new structure;
* `β ≥ 0` is assumed explicitly; the step condition is the product `η * β < 2`;
* as in M3c and M3g, the iterates are nonzero from some step on, and the direction
  `(‖w t‖)⁻¹ • w t` is only meaningful at such steps;
* every statement about convergence carries `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3h does NOT give:
* constant step, `‖z i‖ ≤ 1`, all separable data, any starting point;
* the exponential loss is not smooth on the whole line, so M3h does not apply to it (M3c and
  M3d cover it, with a step tied to the starting loss);
* for the logistic loss M3h gives `η < 8` on data with `‖z i‖ ≤ 1`, which is M3e.2 and M3e.3
  with `B = 1`; M3f is sharper. M3h adds losses, not a better step size;
* the class is still that of M3g (tail exponent 1), not the class of Soudry et al. (2018),
  and is not claimed to contain it;
* no rate for the loss or the direction, and no `ŵ log t + ρ(t)` description.
-/
import ImplicitBias.Spec.M3g

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3h.0** For a loss in the class that is `β`-smooth on the whole line, on separable data
with `‖z i‖ ≤ 1`, from any `w₀` and with a step `η > 0` satisfying `η · β < 2`, the loss along
gradient descent tends to zero. -/
def M3h_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K β : ℝ), IsTailLoss φ φ' a c K → 0 ≤ β →
    (∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2) →
      (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * β < 2 →
        Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0)

/-- **M3h.1** Under the hypotheses of M3h.0, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3h_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K β : ℝ), IsTailLoss φ φ' a c K → 0 ≤ β →
    (∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2) →
      (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * β < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          (∃ T : ℕ, ∀ t, T ≤ t → gdGenFrom φ' z η w₀ t ≠ 0) ∧
            Tendsto (fun t => (‖gdGenFrom φ' z η w₀ t‖)⁻¹ • gdGenFrom φ' z η w₀ t)
              atTop (𝓝 u₀)

/-- **M3h.2** The logistic loss is smooth on the whole line with `β = 1/4`. -/
def M3h_2 : Prop :=
  ∀ s δ : ℝ, Real.log (1 + Real.exp (s + δ))
    ≤ Real.log (1 + Real.exp s) + Real.exp s / (1 + Real.exp s) * δ + 1 / 4 / 2 * δ ^ 2

/-- **M3h.3** The smoothness condition is closed under sums, with constant `β₁ + β₂`. -/
def M3h_3 : Prop :=
  ∀ (φ₁ φ₁' φ₂ φ₂' : ℝ → ℝ) (β₁ β₂ : ℝ),
    (∀ s δ : ℝ, φ₁ (s + δ) ≤ φ₁ s + φ₁' s * δ + β₁ / 2 * δ ^ 2) →
    (∀ s δ : ℝ, φ₂ (s + δ) ≤ φ₂ s + φ₂' s * δ + β₂ / 2 * δ ^ 2) →
      ∀ s δ : ℝ, φ₁ (s + δ) + φ₂ (s + δ)
        ≤ φ₁ s + φ₂ s + (φ₁' s + φ₂' s) * δ + (β₁ + β₂) / 2 * δ ^ 2

end ImplicitBias
