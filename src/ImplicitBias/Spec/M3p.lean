/-
# M3p specification: the remainder is `O(log log t)` on every separable dataset (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3p_0` … `M3p_3`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3p/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3p.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`. The class `IsTailLoss`, the loss `genLoss` and the iteration
`gdGenFrom` are those of `ImplicitBias/Spec/M3g.lean`; gradient descent on the exponential
and the logistic loss from an arbitrary starting point is that of
`ImplicitBias/Spec/M3c.lean`. This file adds no definitions.

M3n.3 proves `w t = ŵ log t + ρ t` with `ρ` bounded under a hypothesis: some dual
certificate of the max-margin direction is positive on every support vector. M3o proves that
the hypothesis holds for almost every dataset. M3p is about the datasets that are left: it
drops the hypothesis and proves `‖ρ t‖ = O(log log t)`, on every separable dataset.

Statements:
* M3p.0: for a loss in the class `IsTailLoss`, on separable data with `‖z i‖ ≤ 1`, from any
  `w₀` and with any step `η > 0` for which the loss tends to zero along gradient descent:
  there is `D` with `‖γ • w t - log t • u₀‖ ≤ D (1 + log (log t))` for all `t ≥ 3`;
* M3p.1, M3p.2, M3p.3: the same conclusion under the step-size conditions of M3n.4 (logistic
  loss, `η · L < 8`), M3n.5 (a `β`-smooth loss in the class, `η · β < 2`) and M3n.6
  (exponential loss, `η · R(w₀) ≤ 1`).

Design choices (to avoid junk-value traps):
* the bound is stated for `t ≥ 3` only. Then `log t > 1`, so `log (log t) > 0` and no value
  of `Real.log` at a non-positive number is used. (`Real.log 0 = 0` in Mathlib, and
  `log (log 2) < 0`.) Since `1 + log (log t) ≥ 1`, the bound is implied by the bounded
  remainder of M3n.3 whenever that applies;
* the constant `D` is not explicit, as in M3n. It may depend on the loss, the data, `η`,
  `w₀` and `u₀`; the order of quantifiers makes it independent of `t`;
* "the loss tends to zero" is a hypothesis of M3p.0, written out as a `Tendsto`, as in
  M3n.1 to M3n.3; M3p.1 to M3p.3 discharge it;
* no dual certificate appears in the statements;
* statements carry `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3p does NOT give:
* as we read Soudry et al. (2018), Theorem 3 states `‖ρ t‖ = O(log log t)` for every
  separable dataset, and derives it from Theorem 13 (Appendix C): with a nested sequence of
  max-margin problems `ŵ_1, …, ŵ_M`, `w t = ∑ₘ ŵ_m log^{∘m} t + ρ t` with `ρ` bounded.
  M3p states only the `O(log log t)` bound. The expansion with iterated logarithms is not
  stated and not proved here, and the proof planned in `docs/proof-M3p.md` is not the
  paper's: it uses one auxiliary direction (the first step of the nesting) and no induction
  over levels;
* nothing is proved about sharpness: we do not show that the remainder is unbounded on any
  dataset, nor that `log log t` is its true order when it is;
* the loss class, the normalisation `‖z i‖ ≤ 1` and the step sizes are those of M3n, with
  the same differences from the paper (tail exponents `μ₊ = μ₋ = 1` in effect; M3p.2 has
  `η β < 2`, narrower than the paper's condition unless `σ_max(Z)² = n`);
* no rate for the direction `w t / ‖w t‖` is stated;
* the loss is the average over samples (the paper uses the sum); no multi-class.
-/
import ImplicitBias.Spec.M3n

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3p.0 (`‖ρ t‖ = O(log log t)` on every separable dataset)** For a loss in the class,
on separable data with `‖z i‖ ≤ 1`, from any `w₀` and with any step `η > 0`: if the loss
tends to zero along gradient descent, then for the max-margin direction `u₀` with margin `γ`
there is `D` with `‖γ • w t - log t • u₀‖ ≤ D (1 + log (log t))` for all `t ≥ 3`. No
hypothesis on dual certificates. -/
def M3p_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
            ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
              ≤ D * (1 + Real.log (Real.log (t : ℝ)))

/-- **M3p.1 (logistic loss, the step sizes of M3f)** On separable data with `‖z i‖ ≤ 1`, if
`(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, then from any `w₀` and with a step `η > 0`
satisfying `η · L < 8` there is `D` with `‖γ • w t - log t • u₀‖ ≤ D (1 + log (log t))` for
all `t ≥ 3`, for gradient descent on the logistic loss. -/
def M3p_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z →
    ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * L < 8 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
            ‖margin z u₀ • gdLogisticFrom z η w₀ t - Real.log (t : ℝ) • u₀‖
              ≤ D * (1 + Real.log (Real.log (t : ℝ)))

/-- **M3p.2 (smooth losses in the class, the step sizes of M3h)** For a loss in the class
that is `β`-smooth on the whole line, on separable data with `‖z i‖ ≤ 1`, from any `w₀` and
with a step `η > 0` satisfying `η · β < 2`: the conclusion of M3p.0. -/
def M3p_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K β : ℝ), IsTailLoss φ φ' a c K → 0 ≤ β →
    (∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2) →
      (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * β < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
            ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
              ≤ D * (1 + Real.log (Real.log (t : ℝ)))

/-- **M3p.3 (exponential loss, the step sizes of M3c)** On separable data with `‖z i‖ ≤ 1`,
from any `w₀` and with a step `η > 0` satisfying `η · R(w₀) ≤ 1`: the conclusion of M3p.0,
for gradient descent on the exponential loss. -/
def M3p_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * expLoss z w₀ ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
        ‖margin z u₀ • gdExpFrom z η w₀ t - Real.log (t : ℝ) • u₀‖
          ≤ D * (1 + Real.log (Real.log (t : ℝ)))

end ImplicitBias
