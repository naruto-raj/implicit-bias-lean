# M3f: the sharp step-size condition for the logistic loss

Status: **statements reviewed and frozen (2026-12-09). All three statements proved (M3f.0 to M3f.2).** Statements:
[`src/ImplicitBias/Spec/M3f.lean`](../src/ImplicitBias/Spec/M3f.lean).

M3e proves convergence for the logistic loss when `η B² < 8`, with `B` a bound on the norms of
the data. M3f replaces `B²` by the constant that actually controls the curvature of the loss.
Notation as in `proof-M3e.md`.

## What is claimed

Let `L` be any real number with `(1/n) ∑ᵢ ⟨v, z_i⟩² ≤ L‖v‖²` for all `v`. On separable data,
from any starting point `w₀`, for the logistic loss:

| | Statement |
|---|---|
| M3f.0 | If `η L < 8`: `R_t → 0` |
| M3f.1 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3f.2 | If `‖z_i‖ ≤ B` for all `i`, then `L = B²` is valid |

The smallest valid `L` is the largest eigenvalue of `(1/n) ∑ᵢ z_i z_iᵀ`, which is
`σ_max(Z)²/n` for the data matrix `Z`. So `η L < 8` with that `L` is the step-size condition
`η < 2/(β σ_max²)` of Soudry et al. for the logistic loss (`β = 1/4`), rewritten for the
averaged loss. The Lean statements do not define `σ_max`; they hold for every valid `L`.

By M3f.2, M3f.0 and M3f.1 contain M3e.2 and M3e.3.

## Why the statements are true (sketch)

**M3f.2.** `⟨v, z_i⟩² ≤ ‖v‖²‖z_i‖² ≤ B²‖v‖²` for each `i`; average.

**One step.** The bound `ℓ(y) ≤ ℓ(x) + σ(x)(y − x) + (y − x)²/8` of M3e, applied to each
sample and averaged, gives

    R(w + v) ≤ R(w) + ⟨G, v⟩ + (1/8)(1/n) ∑ᵢ ⟨v, z_i⟩² ≤ R(w) + ⟨G, v⟩ + (L/8)‖v‖²,

so `R(w − ηG) ≤ R − η(1 − ηL/8)‖G‖²`, a decrease when `ηL < 8`. (`L > 0` on separable data.)

**M3f.0.** The loss never exceeds its starting value `K`. As in M3c.5, `‖G‖ ≥ γQ` and
`R ≤ (1 + nK)Q` (neither needs a bound on the norms) give `R_{t+1} ≤ R_t − cR_t²`, so
`R_t → 0`.

**M3f.1.** The data are finitely many vectors, so `‖z_i‖ ≤ B` for some `B`. Since `R_t → 0`,
some `T` has `η B² R_T ≤ 1`. The iterates from step `T` on are gradient descent started at
`w_T`, to which M3e.1 applies; the direction of a sequence does not depend on its first `T`
terms.

## What M3f still does not do

One loss. No rate for the direction; no `ŵ log t + ρ(t)` description; not the general class of
exponential-tail losses.
