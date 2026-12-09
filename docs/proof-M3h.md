# M3h: any starting point for smooth losses in the class

Status: **statements reviewed and frozen (2026-12-09). All four statements proved (M3h.0 to M3h.3).** Statements:
[`src/ImplicitBias/Spec/M3h.lean`](../src/ImplicitBias/Spec/M3h.lean).

M3g needs a starting point where the loss is already small. M3h removes that condition for
losses in the class that are also smooth on the whole line. Notation as in `proof-M3g.md`.

## What is claimed

Let `φ` be in the class `IsTailLoss φ φ' a c K` and suppose that for some `β ≥ 0`

    φ(s + δ) ≤ φ(s) + φ'(s) δ + (β/2) δ²    for all real s, δ.

On separable data with `‖z_i‖ ≤ 1`, from any `w₀`, with `η > 0` and `η β < 2`:

| | Statement |
|---|---|
| M3h.0 | `R_t → 0` |
| M3h.1 | `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3h.2 | The logistic loss is smooth with `β = 1/4` |
| M3h.3 | The smoothness condition is closed under sums, with `β₁ + β₂` |

## What is not claimed

* The exponential loss is not smooth on the whole line, so M3h does not apply to it.
* For the logistic loss M3h gives `η < 8` on data with `‖z_i‖ ≤ 1`: this is M3e with `B = 1`,
  and M3f is sharper. M3h adds losses, not a better step size.
* The class is still that of M3g (tail exponent 1), not the class of Soudry et al. (2018).
* No rate, and no `ŵ log t + ρ(t)` description.

## Why the statements are true (sketch)

**One step.** Averaging the smoothness bound with `δ_i = -η⟨G, z_i⟩`, `|δ_i| ≤ η‖G‖`:
`R(w - ηG) ≤ R - η‖G‖² + (β/2) η²‖G‖² = R - κ‖G‖²` with `κ = η(1 - ηβ/2) > 0`. So the loss
never exceeds `R₀ = R(w₀)`.

**Comparing `φ'` and `φ` without a small loss.** From the tail condition,
`φ - φ' ≤ c φ φ'`, so `φ ≤ φ'(1 + cφ)`. Each sample has `φ_i ≤ n R ≤ n R₀`, so
`φ_i ≤ (1 + c n R₀) φ'_i`, and averaging, `R ≤ (1 + c n R₀) Ḡ`.

**M3h.0.** `‖G‖ ≥ γḠ ≥ γR/(1 + c n R₀)`, so `R_{t+1} ≤ R_t - κγ²/(1 + c n R₀)² · R_t²`, and
the generic lemma of M3c gives `R_t → 0`.

**M3h.1.** Since `R_t → 0`, there is a step `T` at which the three conditions of M3g hold
(`2cnR_T ≤ 1`, `2ηR_T ≤ 1`, `8KηR_T ≤ 3`). Gradient descent from `w₀`, read from step `T` on,
is gradient descent from `w_T`. M3g.1 applies to it, and shifting the index back changes
neither "nonzero from some step on" nor the limit of the direction.

**M3h.2.** This is the bound `ℓ(y) ≤ ℓ(x) + ℓ'(x)(y - x) + (y - x)²/8` proved for M3e.

**M3h.3.** Add the two inequalities.

## Where the proofs are

`src/ImplicitBias/M3h/`: `Smooth.lean` (M3h.2, M3h.3), `Descent.lean` (M3h.0), `Direction.lean`
(M3h.1), `Shift.lean` (the class is closed under shifts to the right; a supporting lemma, not a
statement of the spec) and `NonVacuity.lean`, which applies M3h.0 and M3h.1 to the loss
`log(1 + exp(s - 1)) + log(1 + exp(s))` on two samples in the plane, from `w₀ = 0` with `η = 1`,
and proves that the start condition of M3g fails there.

The proofs were written against the draft statements before the freeze, at the maintainer's
request; the statements did not change between the draft and the freeze.
