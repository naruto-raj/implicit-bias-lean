/-
# M3g specification: a class of losses with an exponential tail (frozen)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3g_0` … `M3g_5`); this file contains no proofs and no `sorry`. Proofs will live in
`ImplicitBias/M3g/`, and `ImplicitBias/Check.lean` will tie each finished proof to its
statement here. Paper proof: `docs/proof-M3g.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention, margin, separability and the max-margin direction are those of
`ImplicitBias/Spec/M3a.lean`: the loss of a sample is a function of `s = ⟪w, z i⟫`, it is
increasing in `s`, and the tail is `s → -∞`.

M3a to M3f treat two losses, `exp s` and `log (1 + exp s)`. M3g states the result once for
every per-sample loss `φ` in a class `IsTailLoss φ φ' a c K`, where `φ'` is the derivative of
`φ` and `a`, `c`, `K` are constants:

* `φ' > 0`;
* `a · exp (min s 0) ≤ φ s`: the loss is at least `a · exp s` in the tail and at least `a`
  elsewhere;
* `|φ s - φ' s| ≤ c · φ s · φ' s`: the loss and its derivative agree up to a relative error
  proportional to the loss. This is the "exponential tail" condition; `c = 0` forces
  `φ = φ'`, a multiple of `exp`;
* `φ (s + δ) ≤ φ s + φ' s · δ + K · φ' s · δ²` for `|δ| ≤ 1`: smoothness relative to `φ'`.

`exp` is in the class (M3g.2), `log (1 + exp)` is in the class (M3g.3), and the class is
closed under sums (M3g.4), so for instance `exp s + log (1 + exp s)` is covered.

Design choices (to avoid junk-value traps):
* the class is a `Prop`-valued structure on a pair `(φ, φ')`; `φ'` is tied to `φ` by
  `HasDerivAt`, not by `deriv`, so no junk value of `deriv` can enter;
* the gradient and the iteration are written out with `φ'`, as in M3a to M3c;
* the conditions on the starting point and step are products, with no division;
* M3g.5 states that for `exp` and `log (1 + exp)` the new loss and iteration are those of
  M3a to M3c;
* as in M3c, the iterates are nonzero from some step on, and the direction
  `(‖w t‖)⁻¹ • w t` is only meaningful at such steps;
* every statement about convergence carries `[FiniteDimensional ℝ V]` explicitly.

Scope, and what M3g does NOT give:
* constant step, `‖z i‖ ≤ 1`, all separable data;
* the starting point must already have small loss, `2 c n R(w₀) ≤ 1`, and the step must
  satisfy `2 η R(w₀) ≤ 1` and `8 K η R(w₀) ≤ 3`. For `exp` (`c = 0`, `K = 1`) this reads
  `η R(w₀) ≤ 3/8`, which is stronger than the condition `η R(w₀) ≤ 1` of M3c. For
  `log (1 + exp)` it requires `2 n R(w₀) ≤ 1`, whereas M3e and M3f allow any `w₀`. So M3g
  adds losses; it does not replace M3c to M3f;
* the class is not the class of Soudry et al. (2018), Definition 2 (tight exponential tail,
  with a general exponent `μ`); it is a class we chose because the argument of M3a to M3f
  goes through for it. We do not claim that it contains theirs;
* no rate for the direction, and no `ŵ log t + ρ(t)` description.
-/
import ImplicitBias.Spec.M3c

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- A per-sample loss `φ` with derivative `φ'` and an exponential tail at `-∞`, with
constants `a` (lower bound), `c` (tail) and `K` (smoothness). -/
structure IsTailLoss (φ φ' : ℝ → ℝ) (a c K : ℝ) : Prop where
  /-- The constant in the lower bound is positive. -/
  a_pos : 0 < a
  /-- The tail constant is nonnegative. -/
  c_nonneg : 0 ≤ c
  /-- The smoothness constant is nonnegative. -/
  K_nonneg : 0 ≤ K
  /-- `φ'` is the derivative of `φ`. -/
  hasDeriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s
  /-- The loss is strictly increasing in `s`. -/
  deriv_pos : ∀ s : ℝ, 0 < φ' s
  /-- Lower bound: at least `a · exp s` for `s ≤ 0`, at least `a` for `s ≥ 0`. -/
  lower : ∀ s : ℝ, a * Real.exp (min s 0) ≤ φ s
  /-- Exponential tail: `φ` and `φ'` agree up to a relative error proportional to `φ`. -/
  tail : ∀ s : ℝ, |φ s - φ' s| ≤ c * (φ s * φ' s)
  /-- Smoothness relative to `φ'`, for steps of size at most one. -/
  smooth : ∀ s δ : ℝ, |δ| ≤ 1 → φ (s + δ) ≤ φ s + φ' s * δ + K * φ' s * δ ^ 2

/-- The loss `(1/n) ∑ φ ⟪w, z i⟫` for a per-sample loss `φ`. -/
noncomputable def genLoss (φ : ℝ → ℝ) (z : Fin n → V) (w : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, φ ⟪w, z i⟫

/-- The gradient of `genLoss φ`, written out with the derivative `φ'` of `φ`:
`(1/n) ∑ φ' ⟪w, z i⟫ • z i`. -/
noncomputable def gradGenLoss (φ' : ℝ → ℝ) (z : Fin n → V) (w : V) : V :=
  (n : ℝ)⁻¹ • ∑ i, φ' ⟪w, z i⟫ • z i

/-- Gradient descent on `genLoss φ` from `w₀` with constant step `η`; it depends on `φ` only
through its derivative `φ'`. -/
noncomputable def gdGenFrom (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) : ℕ → V
  | 0 => w₀
  | t + 1 => gdGenFrom φ' z η w₀ t - η • gradGenLoss φ' z (gdGenFrom φ' z η w₀ t)

/-- **M3g.0** For a loss in the class, on separable data with `‖z i‖ ≤ 1`, from a starting
point `w₀` with `2 c n R(w₀) ≤ 1` and with a step `η > 0` satisfying `2 η R(w₀) ≤ 1` and
`8 K η R(w₀) ≤ 3`, the loss along gradient descent tends to zero. -/
def M3g_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1 → 2 * η * genLoss φ z w₀ ≤ 1 →
        8 * K * η * genLoss φ z w₀ ≤ 3 →
          Tendsto (fun t => genLoss φ z (gdGenFrom φ' z η w₀ t)) atTop (𝓝 0)

/-- **M3g.1** Under the hypotheses of M3g.0, the iterates are nonzero from some step on and
their direction converges to the max-margin direction. -/
def M3g_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (a c K : ℝ), IsTailLoss φ φ' a c K →
    (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ (w₀ : V) (η : ℝ), 0 < η →
      2 * c * (n : ℝ) * genLoss φ z w₀ ≤ 1 → 2 * η * genLoss φ z w₀ ≤ 1 →
        8 * K * η * genLoss φ z w₀ ≤ 3 →
          ∀ u₀ : V, IsMaxMarginDir z u₀ →
            (∃ T : ℕ, ∀ t, T ≤ t → gdGenFrom φ' z η w₀ t ≠ 0) ∧
              Tendsto (fun t => (‖gdGenFrom φ' z η w₀ t‖)⁻¹ • gdGenFrom φ' z η w₀ t)
                atTop (𝓝 u₀)

/-- **M3g.2** The exponential loss is in the class, with `a = 1`, `c = 0`, `K = 1`. -/
def M3g_2 : Prop :=
  IsTailLoss Real.exp Real.exp 1 0 1

/-- **M3g.3** The logistic loss is in the class, with `a = 1/2`, `c = 1`, `K = 1`. -/
def M3g_3 : Prop :=
  IsTailLoss (fun s => Real.log (1 + Real.exp s))
    (fun s => Real.exp s / (1 + Real.exp s)) (1 / 2) 1 1

/-- **M3g.4** The class is closed under sums. -/
def M3g_4 : Prop :=
  ∀ (φ₁ φ₁' φ₂ φ₂' : ℝ → ℝ) (a₁ c₁ K₁ a₂ c₂ K₂ : ℝ),
    IsTailLoss φ₁ φ₁' a₁ c₁ K₁ → IsTailLoss φ₂ φ₂' a₂ c₂ K₂ →
      IsTailLoss (fun s => φ₁ s + φ₂ s) (fun s => φ₁' s + φ₂' s)
        (a₁ + a₂) (max c₁ c₂) (max K₁ K₂)

/-- **M3g.5 (consistency)** For `exp` and for `log (1 + exp)`, the loss and the iteration of
this file are those of M3a to M3c. -/
def M3g_5 (z : Fin n → V) : Prop :=
  (∀ w : V, genLoss Real.exp z w = expLoss z w) ∧
  (∀ (η : ℝ) (w₀ : V) (t : ℕ), gdGenFrom Real.exp z η w₀ t = gdExpFrom z η w₀ t) ∧
  (∀ w : V, genLoss (fun s => Real.log (1 + Real.exp s)) z w = logisticLoss z w) ∧
  (∀ (η : ℝ) (w₀ : V) (t : ℕ),
    gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t = gdLogisticFrom z η w₀ t)

end ImplicitBias
