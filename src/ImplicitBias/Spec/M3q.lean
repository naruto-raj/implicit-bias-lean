/-
# M3q specification: the loss class and step sizes of Soudry et al. (2018), Theorem 3 (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3q_0` … `M3q_5`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3q/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper plan: `docs/proof-M3q.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`; the loss `genLoss` and the iteration `gdGenFrom` are those of
`ImplicitBias/Spec/M3g.lean`; support vectors are those of `ImplicitBias/Spec/M3m.lean`;
`HasTightExpTail` (Definition 2 of the paper, as we read it) is that of
`ImplicitBias/Spec/M3n.lean`. M3n, M3o and M3p are not changed by this file.

M3n to M3p describe gradient descent for the class `IsTailLoss`, whose tail exponents are
`1` in effect, on data with `‖z i‖ ≤ 1`. M3q states the same results for the loss class of
the paper as we read it (Assumptions 2 and 3: a smooth loss whose derivative has a tight
exponential tail with any exponents `μ₊, μ₋ > 0`), with the paper's step-size range, and with
no normalisation of the data.

One new definition, `IsSmoothTailLoss φ φ' β c a μp μm up um`, in the variable `s = -u` of
this repository (`φ s = ℓ (-s)`, so `φ' > 0` and the tail is at `s → -∞`):

* `φ' s` is the derivative of `φ` at `s`; `φ > 0`; `φ' > 0`; `φ s → 0` as `s → -∞`;
* smoothness, in the form used in M3h: `φ (s + δ) ≤ φ s + φ' s δ + (β/2) δ²` for all `s`, `δ`.
  A `β`-Lipschitz derivative (the paper's Assumption 2) implies this bound; the bound is all
  that is used, so the hypothesis here is the weaker one;
* `φ'` is bounded below by a positive constant on every half-line `[S, ∞)`. As we read it,
  the paper has `lim sup_{u → -∞} ℓ'(u) < 0`; with `ℓ' < 0` and continuity this gives the
  condition here, which is the form that is used;
* `u ↦ φ' (-u)` (that is, `-ℓ'`) has a tight exponential tail with constants
  `c, a, μp, μm, up, um` (Assumption 3 and Definition 2).

Step sizes: `η > 0` with `η · β · L < 2`, where `(1/n) ∑ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, as
in M3f. The smallest such `L` is `σ_max(Z)² / n`, so for the average loss used here this is,
as we read it, the paper's condition `η < 2 β⁻¹ σ_max⁻²` (stated there for the sum).

Statements:
* M3q.0: the logistic loss is in the class, with `β = 1/4` and all six tail constants `1`;
* M3q.1: for a loss in the class, on separable data, from any `w₀`, with `η β L < 2`: the
  loss tends to zero along gradient descent;
* M3q.2: …and for the max-margin direction `u₀` with margin `γ` there is `D` with
  `‖(a γ) • w t - log t • u₀‖ ≤ D (1 + log (log t))` for all `t ≥ 3`;
* M3q.3: …and if some dual certificate is positive on every support vector, there is `D` with
  `‖(a γ) • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`;
* M3q.4: for almost every dataset (Lebesgue measure, as in M3o), the conclusion of M3q.3 with
  no hypothesis on certificates;
* M3q.5: under the hypotheses of M3q.1, `w t ≠ 0` from some step on and
  `w t / ‖w t‖ → u₀`.

Design choices (to avoid junk-value traps):
* the tail constant `a` is not normalised to `1`: the iterates grow like `log t / (a γ)`, so
  the statements have `(a γ) • w t`. The paper assumes `a = c = 1` without loss of generality;
* step condition as a product, `η * β * L < 2`; no division; `L` quantified as in M3f;
* `0 ≤ β` is not assumed separately: no loss satisfies the class conditions with `β < 0`
  (this remark is not a formal statement of this file);
* `log t` appears for `t ≥ 1` only and `log (log t)` for `t ≥ 3` only, as in M3n and M3p;
* constants `D` are not explicit; the order of quantifiers makes them independent of `t`;
* M3q.4 is of the form `∀ᵐ z, P z` with everything else quantified inside, as in M3o;
* statements about gradient descent carry `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3q does NOT give:
* the exponential loss is not in the class (it is not smooth on the whole line); as we read
  it, it is not in the paper's class either. M3n.6, M3o.2 and M3p.3 cover it;
* nothing about the limit of the remainder (the paper's Theorem 4), nothing about sharpness
  of `log log t`, and no nested expansion (the paper's Theorem 13);
* the loss is the average over samples (the paper uses the sum); no multi-class;
* M3q.4 is about signed samples `z`, as M3o; the translation to `x` is not formalised;
* the class is our reading of Assumptions 2 and 3, made through an automated reading of the
  arXiv PDF (not line by line). The two conditions written in a different form from the
  paper's are listed above.
-/
import ImplicitBias.Spec.M3o
import ImplicitBias.Spec.M3p

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace ImplicitBias

/-- The loss class of M3q: smooth, with a derivative that has a tight exponential tail.
Our reading of Assumptions 2 and 3 of Soudry et al. (2018), in the variable `s = -u`. -/
structure IsSmoothTailLoss (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ) : Prop where
  /-- `φ' s` is the derivative of `φ` at `s`. -/
  hasDeriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s
  /-- The loss is positive. -/
  pos : ∀ s : ℝ, 0 < φ s
  /-- The loss is strictly increasing in `s` (decreasing in the paper's `u`). -/
  deriv_pos : ∀ s : ℝ, 0 < φ' s
  /-- The loss tends to zero in the tail. -/
  tendsto_zero : Tendsto φ atBot (𝓝 0)
  /-- Smoothness, as in M3h. -/
  smooth : ∀ s δ : ℝ, φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2
  /-- Away from the tail the derivative is bounded below by a positive constant. -/
  deriv_lower : ∀ S : ℝ, ∃ m : ℝ, 0 < m ∧ ∀ s : ℝ, S ≤ s → m ≤ φ' s
  /-- Minus the derivative of the paper's loss has a tight exponential tail. -/
  tail : HasTightExpTail (fun u => φ' (-u)) c a μp μm up um

/-- **M3q.0 (the logistic loss is in the class)** with `β = 1/4` and all tail constants `1`. -/
def M3q_0 : Prop :=
  IsSmoothTailLoss (fun s => Real.log (1 + Real.exp s))
    (fun s => Real.exp s / (1 + Real.exp s)) (1 / 4) 1 1 1 1 1 1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3q.1 (the loss tends to zero, the paper's step sizes)** For a loss in the class, on
separable data, if `(1/n) ∑ᵢ ⟪v, z i⟫² ≤ L ‖v‖²` for all `v`, from any `w₀` and with a step
`η > 0` satisfying `η · β · L < 2`: the loss tends to zero along gradient descent. -/
def M3q_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ), IsSmoothTailLoss φ φ' β c a μp μm up um →
    Separable z → ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * β * L < 2 →
        Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0)

/-- **M3q.2 (`w t = ŵ log t + ρ t` with `‖ρ t‖ = O(log log t)`, every separable dataset)**
Under the hypotheses of M3q.1, with `u₀` the max-margin direction and `γ` its margin, there
is `D` with `‖(a γ) • w t - log t • u₀‖ ≤ D (1 + log (log t))` for all `t ≥ 3`. -/
def M3q_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ), IsSmoothTailLoss φ φ' β c a μp μm up um →
    Separable z → ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * β * L < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          ∃ D : ℝ, ∀ t : ℕ, 3 ≤ t →
            ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖
              ≤ D * (1 + Real.log (Real.log (t : ℝ)))

/-- **M3q.3 (bounded remainder under positive dual weights)** Under the hypotheses of M3q.1:
if a dual certificate `α` is positive on every support vector, there is `D` with
`‖(a γ) • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`. -/
def M3q_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ), IsSmoothTailLoss φ φ' β c a μp μm up um →
    Separable z → ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * β * L < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ → ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
          u₀ = -∑ i, α i • z i → (∀ i, α i * (-⟪u₀, z i⟫ - margin z u₀) = 0) →
            (∀ i, IsSupportVector z u₀ i → 0 < α i) →
              ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3q.4 (bounded remainder for almost every dataset)** For almost every dataset `z` of
`n` samples in `V`: if `z` is separable, then for every loss in the class, every valid `L`,
every `w₀` and every step `η > 0` with `η · β · L < 2`, there is `D` with
`‖(a γ) • w t - log t • u₀‖ ≤ D` for all `t ≥ 1`. -/
def M3q_4 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (n : ℕ) [NeZero n] : Prop :=
  ∀ᵐ z : Fin n → V ∂(volume : Measure (Fin n → V)),
    Separable z →
      ∀ (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ), IsSmoothTailLoss φ φ' β c a μp μm up um →
        ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
          ∀ (w₀ : V) (η : ℝ), 0 < η → η * β * L < 2 →
            ∀ u₀ : V, IsMaxMarginDir z u₀ →
              ∃ D : ℝ, ∀ t : ℕ, 1 ≤ t →
                ‖(a * margin z u₀) • gdGenFrom φ' z η w₀ t - Real.log (t : ℝ) • u₀‖ ≤ D

/-- **M3q.5 (convergence in direction)** Under the hypotheses of M3q.1, with `u₀` the
max-margin direction: `w t ≠ 0` from some step on, and `w t / ‖w t‖ → u₀`. -/
def M3q_5 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (β c a μp μm up um : ℝ), IsSmoothTailLoss φ φ' β c a μp μm up um →
    Separable z → ∀ L : ℝ, (∀ v : V, (n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2) →
      ∀ (w₀ : V) (η : ℝ), 0 < η → η * β * L < 2 →
        ∀ u₀ : V, IsMaxMarginDir z u₀ →
          (∃ T : ℕ, ∀ t : ℕ, T ≤ t → gdGenFrom φ' z η w₀ t ≠ 0) ∧
            Tendsto (fun t => ‖gdGenFrom φ' z η w₀ t‖⁻¹ • gdGenFrom φ' z η w₀ t) atTop (𝓝 u₀)

end ImplicitBias
