# M3e: wider step sizes for the logistic loss

Status: **statements reviewed and frozen (2026-12-09). All four statements proved (M3e.0 to M3e.3).** Statements:
[`src/ImplicitBias/Spec/M3e.lean`](../src/ImplicitBias/Spec/M3e.lean).

M3d proves convergence for the logistic loss when `η B² ≤ 1`. M3e widens the step size.
Notation as in `proof-M3b.md` and `proof-M3c.md`: `R` is the logistic loss, `Q` the average
derivative, `G` the gradient, `γ` the maximal margin, `ū` the max-margin direction,
`ℓ(s) = log(1 + eˢ)`, `σ = ℓ'`.

## What is claimed

Let `‖z_i‖ ≤ B` for all `i`, on separable data, from any starting point `w₀`, logistic loss.

| | Statement |
|---|---|
| M3e.0 | If `η B² R(w₀) ≤ 1`: `R_t → 0` |
| M3e.1 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3e.2 | If `η B² < 8`: `R_t → 0` |
| M3e.3 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |

M3e.2 and M3e.3 contain M3d.2 and M3d.3 (`η B² ≤ 1`).

## Why the statements are true (sketch)

By the rescaling of M3d it is enough to treat `B = 1`.

**Small starting loss (M3e.0, M3e.1).** Suppose `ηR(w) ≤ 1`. Since `‖G‖ ≤ Q ≤ R`, the step
`v = −ηG` has `‖v‖ ≤ ηQ ≤ 1`, so the local bound of M3b applies,
`R(w + v) ≤ R + ⟨G, v⟩ + ¾‖v‖²Q`, and gives `R' ≤ R − η‖G‖²(1 − ¾ηQ) ≤ R − (η/4)‖G‖²`. So the
loss decreases and `ηR_t ≤ 1` persists. As in M3c.5, `R ≤ (1 + nR_0)Q` and `‖G‖ ≥ γQ` give
`R_{t+1} ≤ R_t − cR_t²`, hence `R_t → 0`. The potential `log R + γ‖w‖ + (4n + 3η)R` does not
increase (the computation of M3b, with `η ≤ 1` no longer used), which gives
`margin(w_t) ≥ γ‖w_t‖ − C` and then the direction, as in M3c.6.

**The smoothness range (M3e.2, M3e.3).** The new ingredient is a bound valid for steps of any
size:

    ℓ(y) ≤ ℓ(x) + σ(x)(y − x) + (y − x)² / 8      for all real x, y.

Proof: `k(x) = x/4 − σ(x)` has derivative `1/4 − eˣ/(1 + eˣ)² ≥ 0`, so `k` is nondecreasing.
The gap `H(y) = ℓ(x) + σ(x)(y − x) + (y − x)²/8 − ℓ(y)` has `H(x) = 0` and
`H'(y) = k(y) − k(x)`, which is `≥ 0` for `y ≥ x` and `≤ 0` for `y ≤ x`. So `H ≥ 0`.

Averaging over the samples (`|⟨v, z_i⟩| ≤ ‖v‖`): `R(w + v) ≤ R + ⟨G, v⟩ + ‖v‖²/8`, hence

    R(w − ηG) ≤ R − η(1 − η/8)‖G‖²,

a decrease whenever `0 < η < 8`. As before this gives `R_{t+1} ≤ R_t − cR_t²` and `R_t → 0`
(M3e.2). For the direction: since `R_t → 0`, some `T` has `ηR_T ≤ 1`. The iterates from step
`T` on are gradient descent started at `w_T`, to which M3e.1 (with `B = 1`) applies; the
direction of a sequence does not depend on its first `T` terms.

## What M3e still does not do

One loss (the logistic loss; the exponential loss is not globally smooth, and M3d already
covers it under `η B² R(w₀) ≤ 1`). No rate for the direction; no `ŵ log t + ρ(t)` description;
not the general class of exponential-tail losses.
