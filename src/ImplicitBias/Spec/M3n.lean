/-
# M3n specification: `w t = ŵ log t + ρ t` for a class of losses, logistic included (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3n_0` … `M3n_6`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3n/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3n.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`. The class `IsTailLoss`, the loss `genLoss` and the iteration
`gdGenFrom` are those of `ImplicitBias/Spec/M3g.lean`; support vectors are those of
`ImplicitBias/Spec/M3m.lean`.

M3l and M3m describe gradient descent on the exponential loss, started at `0` with
`0 < η ≤ 1`: `w t = ŵ log t + ρ t` with `ρ` bounded. M3n proves the same description

* for every loss in the class `IsTailLoss` of M3g (it contains `exp`, `log (1 + exp)` and
  their sums),
* from any starting point,
* for every step size for which the loss tends to zero along gradient descent.

The last point is a hypothesis of M3n.1 to M3n.3, written out as a `Tendsto`. M3n.4 to M3n.6
then discharge it with results already proved, which says precisely which step sizes are
covered:

* M3n.4, logistic loss: any `w₀`, any `η > 0` with `η · L < 8`, where
  `(1/n) ∑ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v` (M3f). The smallest such `L` is `σ_max(Z)² / n`;
* M3n.5, any loss in the class that is `β`-smooth on the whole line: any `w₀`, any `η > 0`
  with `η · β < 2` (M3h);
* M3n.6, exponential loss: any `w₀`, any `η > 0` with `η · R(w₀) ≤ 1` (M3c).

One new definition: `HasTightExpTail`, Definition 2 of Soudry et al. (2018) as we read it,
written in the paper's own variable `u = -s`. M3n.0 states that `exp` and the logistic loss
satisfy it (for minus the derivative of the loss, as in the paper's Assumption 3). It is
used in no other statement of this file: see "Scope" below.

Statements:
* M3n.0: `exp` and the logistic loss have a tight exponential tail in the paper's sense;
* M3n.1: the loss is of exact order `1 / t`: `c₁ ≤ t · R (w t) ≤ c₂` for `t ≥ 1`;
* M3n.2: `|γ ⟪w t, u₀⟫ - log t| ≤ D` and `|γ ‖w t‖ - log t| ≤ D` for `t ≥ 1`;
* M3n.3: if some dual certificate is positive on every support vector, there is `D` with
  `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`;
* M3n.4, M3n.5, M3n.6: the conclusion of M3n.3 under the step-size conditions above.

Design choices (to avoid junk-value traps):
* the constants `c₁`, `c₂`, `D` are not explicit, as in M3m.2 and M3m.3: the proofs restart
  the iteration at a step where the loss is small, and that step is not explicit. They may
  depend on the loss, the data, `η`, `w₀` and `u₀`; the order of quantifiers makes them
  independent of `t`;
* "the loss tends to zero" is a hypothesis, not a definition, so M3n.1 to M3n.3 do not
  depend on how it is obtained;
* `log t` appears only for `t ≥ 1`; `c₁ > 0` is part of M3n.1;
* in `HasTightExpTail` all six constants are required to be positive, as in the paper;
* statements about gradient descent carry `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3n does NOT give:
* the class is `IsTailLoss`, not the class of Soudry et al. (2018). In effect `IsTailLoss`
  has tail exponents `μ₊ = μ₋ = 1`. The paper allows any `μ₊, μ₋ > 0`; for exponents below
  `1` our argument does not go through as it stands, and nothing is claimed. We also do not
  prove that every loss in `IsTailLoss` satisfies `HasTightExpTail`, nor the converse;
* `‖z i‖ ≤ 1` is assumed throughout (the paper has no such normalisation);
* for the logistic loss the step-size condition of M3n.4 is, as we read it, the one of
  Theorem 3 of the paper (`η < 2 β⁻¹ σ_max⁻²` for the sum of the losses, `β = 1/4`), on
  data with `‖z i‖ ≤ 1`. For other smooth losses in the class, M3n.5 has `η β < 2`, which
  is narrower than the paper's condition unless `σ_max(Z)² = n`;
* the remainder is bounded, with a bound that is not explicit; nothing is said about its
  limit (the paper's Theorem 4);
* the hypothesis of M3n.3 can fail, as in M3m.3; nothing is proved about how many datasets
  satisfy it, and nothing about the `O(log log t)` case;
* the loss is the average over samples (the paper uses the sum); no multi-class.
-/
import ImplicitBias.Spec.M3f
import ImplicitBias.Spec.M3h
import ImplicitBias.Spec.M3m

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Definition 2 of Soudry et al. (2018), as we read it: `f` has a tight exponential tail
with positive constants `c`, `a`, `μp`, `μm`, `up`, `um` if
`f u ≤ c (1 + exp (-μp u)) exp (-a u)` for `u > up` and
`f u ≥ c (1 - exp (-μm u)) exp (-a u)` for `u > um`. Here `u` is the paper's variable; in
the convention of this repository `u = -s`. -/
def HasTightExpTail (f : ℝ → ℝ) (c a μp μm up um : ℝ) : Prop :=
  0 < c ∧ 0 < a ∧ 0 < μp ∧ 0 < μm ∧ 0 < up ∧ 0 < um ∧
    (∀ u : ℝ, up < u → f u ≤ c * (1 + Real.exp (-(μp * u))) * Real.exp (-(a * u))) ∧
    (∀ u : ℝ, um < u → c * (1 - Real.exp (-(μm * u))) * Real.exp (-(a * u)) ≤ f u)

/-- **M3n.0 (`exp` and the logistic loss are in the paper's tail class)** In the paper's
variable `u = -s`, minus the derivative of the loss is `exp (-u)` for the exponential loss
and `exp (-u) / (1 + exp (-u))` for the logistic loss. Both have a tight exponential tail
with all six constants equal to `1`. -/
def M3n_0 : Prop :=
  HasTightExpTail (fun u => Real.exp (-u)) 1 1 1 1 1 1 ∧
    HasTightExpTail (fun u => Real.exp (-u) / (1 + Real.exp (-u))) 1 1 1 1 1 1

/-- **M3n.1 (the loss is of exact order `1 / t`)** For a loss in the class, on separable data
with `‖z i‖ ≤ 1`, from any `w₀` and with any step `η > 0`: if the loss tends to zero along
gradient descent, there are `c₁ > 0` and `c₂` with `c₁ ≤ t · R (w t) ≤ c₂` for `t ≥ 1`. -/
def M3n_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ t : ℕ, 1 ≤ t →
          c₁ ≤ (t : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t) ∧
            (t : ℝ) * genLoss φ z (gdGenFrom φ' z η w₀ t) ≤ c₂

/-- **M3n.2 (the component along `u₀` and the norm are `log t / γ` up to a constant)** Under
the hypotheses of M3n.1, with `u₀` the max-margin direction and `γ` its margin, there is `D`
with `|γ ⟪w t, u₀⟫ - log t| ≤ D` and `|γ ‖w t‖ - log t| ≤ D` for `t ≥ 1`. -/
def M3n_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
            |margin z u₀ * ⟪gdGenFrom φ' z η w₀ t, u₀⟫ - Real.log (t : ℝ)| ≤ D ∧
              |margin z u₀ * ‖gdGenFrom φ' z η w₀ t‖ - Real.log (t : ℝ)| ≤ D

/-- **M3n.3 (`w t = ŵ log t + ρ t` with `ρ` bounded, under positive dual weights)** Under
the hypotheses of M3n.1: if a dual certificate `α` is positive on every support vector,
there is `D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`. -/
def M3n_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0) →
        ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
          u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
            (∀ i, IsSupportVector z u₀ i → 0 < α i) →
              ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3n.4 (logistic loss, the step sizes of M3f)** On separable data with `‖z i‖ ≤ 1`, if
`(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, then from any `w₀` and with a step `η > 0`
satisfying `η · L < 8`: if a dual certificate is positive on every support vector, there is
`D` with `‖γ • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`, for gradient descent on the logistic
loss. -/
def M3n_4 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z →
    ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * L < 8 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
          u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
            (∀ i, IsSupportVector z u₀ i → 0 < α i) →
              ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                ‖margin z u₀ • gdLogisticFrom z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3n.5 (smooth losses in the class, the step sizes of M3h)** For a loss in the class
that is `β`-smooth on the whole line, on separable data with `‖z i‖ ≤ 1`, from any `w₀` and
with a step `η > 0` satisfying `η · β < 2`: the conclusion of M3n.3. -/
def M3n_5 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K β : ℝ), IsTailLoss φ φ' a c K → 0 ≤ β →
    (∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2) →
      (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * β < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
          u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
            (∀ i, IsSupportVector z u₀ i → 0 < α i) →
              ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                ‖margin z u₀ • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3n.6 (exponential loss, the step sizes of M3c)** On separable data with `‖z i‖ ≤ 1`,
from any `w₀` and with a step `η > 0` satisfying `η · R(w₀) ≤ 1`: the conclusion of M3n.3,
for gradient descent on the exponential loss. This extends M3m.3 (`w₀ = 0`, `η ≤ 1`). -/
def M3n_6 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η → η * expLoss z w₀ ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
        (∀ i, IsSupportVector z u₀ i → 0 < α i) →
          ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
            ‖margin z u₀ • gdExpFrom z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

end ImplicitBias
