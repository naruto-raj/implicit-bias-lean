# M3g: a class of losses with an exponential tail

Status: **statements reviewed and frozen (2026-12-09). All six statements proved (M3g.0 to M3g.5).** Statements:
[`src/ImplicitBias/Spec/M3g.lean`](../src/ImplicitBias/Spec/M3g.lean).

M3a to M3f treat two losses. M3g states the result once for a class of losses. Convention as
in M3a: the loss of sample `i` is `φ(s_i)` with `s_i = ⟨w, z_i⟩`, increasing in `s`, and the
tail is `s → -∞`. `R(w) = (1/n) ∑ᵢ φ(s_i)`, `Ḡ(w) = (1/n) ∑ᵢ φ'(s_i)`,
`G(w) = (1/n) ∑ᵢ φ'(s_i) z_i` (the gradient), `γ` the maximal margin, `ū` its direction.

## The class

`IsTailLoss φ φ' a c K` (with `a > 0`, `c ≥ 0`, `K ≥ 0`) means, for all real `s`:

| | Condition | Role |
|---|---|---|
| derivative | `φ'(s)` is the derivative of `φ` at `s` | so that the iteration is gradient descent |
| increasing | `φ'(s) > 0` | |
| lower | `a · exp(min(s, 0)) ≤ φ(s)` | turns a small loss into a large margin |
| tail | `|φ(s) - φ'(s)| ≤ c · φ(s) · φ'(s)` | `φ' ≈ φ` when the loss is small |
| smooth | `φ(s + δ) ≤ φ(s) + φ'(s) δ + K φ'(s) δ²` for `|δ| ≤ 1` | one-step descent |

## What is claimed

| | Statement |
|---|---|
| M3g.0 | Loss in the class, `‖z_i‖ ≤ 1`, separable, `2cn R(w₀) ≤ 1`, `2η R(w₀) ≤ 1`, `8Kη R(w₀) ≤ 3`: `R_t → 0` |
| M3g.1 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3g.2 | `exp` is in the class with `(a, c, K) = (1, 0, 1)` |
| M3g.3 | `log(1 + exp)` is in the class with `(a, c, K) = (1/2, 1, 1)` |
| M3g.4 | The class is closed under sums, with `(a₁ + a₂, max c, max K)` |
| M3g.5 | For those two losses, the loss and iteration here are those of M3a to M3c |

## What is not claimed

* The class is **not** the class of Soudry et al. (2018) (tight exponential tail with a
  general exponent). It is a class for which the argument of M3a to M3f goes through. We do
  not claim that it contains theirs.
* M3g.0 needs a starting point that is already in the tail (`2cn R(w₀) ≤ 1`) and a step
  tied to the starting loss. For `exp` this is `η R(w₀) ≤ 3/8`, stronger than M3c's
  `η R(w₀) ≤ 1`; for the logistic loss it needs `2n R(w₀) ≤ 1`, whereas M3e and M3f allow any
  `w₀`. M3g adds losses; it does not replace M3c to M3f. Removing the condition on `w₀` needs
  a global smoothness assumption and a restart argument as in M3e; that would be a later
  milestone.
* No rate for the direction and no `ŵ log t + ρ(t)` description.

## Why the statements are true (sketch)

Write `φ_i = φ(s_i)`, `φ'_i = φ'(s_i)`. Suppose `2cn R ≤ 1`. Each `φ_i ≤ n R`, so `c φ_i ≤ 1/2`.

**Comparing `φ'` and `φ`.** From *tail*: `φ'_i (1 - c φ_i) ≤ φ_i`, so `φ'_i ≤ 2 φ_i`; and
`φ_i ≤ φ'_i (1 + c φ_i)`, so `φ_i ≤ (3/2) φ'_i`. Averaging: `(2/3) R ≤ Ḡ ≤ 2R`.

**One-step descent.** Let `w⁺ = w - ηG` and `δ_i = -η⟨G, z_i⟩`. Then
`|δ_i| ≤ η‖G‖ ≤ ηḠ ≤ 2ηR ≤ 1`, so *smooth* applies to each sample. Averaging, with
`(1/n) ∑ φ'_i δ_i = -η‖G‖²` and `(1/n) ∑ φ'_i δ_i² ≤ η²‖G‖² Ḡ`:

    R(w⁺) ≤ R - η‖G‖² (1 - KηḠ) ≤ R - (η/4)‖G‖²,

because `KηḠ ≤ 2KηR ≤ 3/4`. In particular `R(w⁺) ≤ R`, so the three conditions hold again at
`w⁺`, and by induction at every step.

**M3g.0.** `‖G‖ ≥ ⟨G, -ū⟩ ≥ γḠ ≥ (2/3)γR`, so `R_{t+1} ≤ R_t - (ηγ²/9) R_t²`, and the generic
lemma of M3c gives `R_t → 0`.

**M3g.1.** As in M3a to M3f, a potential `log R_t + γ‖w_t‖ + A R_t` is non-increasing, here
with `A = (8Kη + 12cn)/γ²` (the Lean proof uses the same potential multiplied by `γ²`). The
term `A R_t` absorbs two errors: `R ≤ Ḡ + 2cnR²` (from the tail condition) and the factor
`1 - KηḠ ≥ 1 - 2KηR` in the descent step. So `γ‖w_t‖ ≤ -log R_t + C`. Once `R_t < a/n`, every `s_i < 0` and
*lower* gives `R_t ≥ (a/n) exp(max_i s_i)`, i.e. `-log R_t ≤ margin(w_t) + log(n/a)`. So
`γ‖w_t‖ - C' ≤ margin(w_t)` from some step on, and *lower* also gives
`(a/n) exp(-‖w_t‖) ≤ R_t → 0`. The generic direction lemma of M3c finishes.

**M3g.2.** `c = 0` is immediate; *smooth* is `e^δ ≤ 1 + δ + δ²` for `|δ| ≤ 1`.

**M3g.3.** With `x = e^s`: `φ = log(1+x)`, `φ' = x/(1+x)`. *tail*: `φ' ≤ φ`, and
`φ - φ' ≤ φ φ'` is `log(1+x) ≤ x`. *lower*: `log(1+x) ≥ x/(1+x) ≥ x/2` for `x ≤ 1`, and
`log 2 ≥ 1/2`. *smooth*: `φ'(s+δ) ≤ e^δ φ'(s)` for `δ ≥ 0` and `≥` for `δ ≤ 0`; integrate.

**M3g.4.** Each condition is additive; for *tail*,
`c₁φ₁φ₁' + c₂φ₂φ₂' ≤ max(c₁,c₂)(φ₁+φ₂)(φ₁'+φ₂')`.

**M3g.5.** By unfolding, and induction on `t`.

## Numerical check (not a proof)

Before drafting, the class conditions for `exp`, `log(1+exp)` and their sum, the one-step
descent inequality and the monotonicity of the potential were checked numerically on random
separable data (`sanity/m3g.py` in the working notes; not part of the repository).

## Where the proofs are

`src/ImplicitBias/M3g/`: `Basic.lean` (M3g.5), `Instances.lean` (M3g.2, M3g.4),
`Logistic.lean` (M3g.3), `Descent.lean` (M3g.0), `Direction.lean` (M3g.1), and
`NonVacuity.lean`, which applies M3g.0 and M3g.1 to the loss `exp s + log(1 + exp s)` on two
samples in the plane, from the starting point `(7, 7)` with `η = 1`.
