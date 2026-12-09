# M3c: loss rates, and any starting point

Status: **statements reviewed and frozen (2026-12-09). All seven statements proved (M3c.0 to M3c.6).** Statements:
[`src/ImplicitBias/Spec/M3c.lean`](../src/ImplicitBias/Spec/M3c.lean).

M3c extends M3a (exponential loss) and M3b (logistic loss) in two directions. Notation as in
`proof-M3a.md` and `proof-M3b.md`: `R` is the loss, `G` its gradient, `γ` the maximal margin,
`ū` the max-margin direction, `z_i = -y_i x_i` with `‖z_i‖ ≤ 1`.

## What is claimed

| | Statement |
|---|---|
| M3c.0 | Exponential loss from `0`, `η ≤ 1`: `(1 + (ηγ²/4) t) R_t ≤ 1` |
| M3c.1 | Logistic loss from `0`, `η ≤ 1`: `(1 + (ηγ²/(4(1+n)²)) t) R_t ≤ 1` |
| M3c.2 | The "from `w₀`" iterations started at `0` are the iterations of M3a and M3b |
| M3c.3 | Exponential loss from any `w₀`, `η R(w₀) ≤ 1`: `R_t → 0` |
| M3c.4 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3c.5 | Logistic loss from any `w₀`, `η ≤ 1`: `R_t → 0` |
| M3c.6 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |

## Why the statements are true (sketch)

**M3c.0, M3c.1.** Already proved as internal lemmas of M3a and M3b
(`one_add_mul_expLoss_gdExp_le`, `one_add_mul_logisticLoss_gdLogistic_le`). M3c only promotes
them to reviewed statements.

**M3c.2.** Induction on `t`; both sides satisfy the same recursion.

**M3c.3 (exponential, any start).** The one-step bound of M3a,
`R(w − ηG) ≤ R − (η/4)‖G‖²`, used `η ≤ 1` and `R ≤ 1` only through `ηR ≤ 1`: the step has
length `η‖G‖ ≤ ηR ≤ 1`, and then `R(w + v) ≤ R + ⟨G, v⟩ + ¾‖v‖²R` gives
`R' ≤ R − η‖G‖²(1 − ¾ηR)`. So if `ηR(w₀) ≤ 1` the loss decreases, `ηR_t ≤ 1` persists, and
with `‖G‖ ≥ γR` we get `R_{t+1} ≤ R_t − (ηγ²/4)R_t²`, hence `R_t → 0`.

**M3c.4.** The potential `log R + γ‖w‖ + 3ηR` does not increase (same computation as M3a,
again needing only `ηR ≤ 1`). So `margin(w_t) ≥ γ‖w_t‖ − C` with
`C = log R(w₀) + γ‖w₀‖ + 3ηR(w₀) + log n`. Since `R(w) ≥ exp(−‖w‖)` and `R_t → 0`,
`‖w_t‖ → ∞`; in particular `w_t ≠ 0` from some step on.
Lemma A of M3a (`‖w/‖w‖ − ū‖² ≤ 4C/(γ‖w‖)`) then gives the direction.

**M3c.5 (logistic, any start).** The one-step bound `R' ≤ R − (η/4)‖G‖²` of M3b holds for
every `w` when `η ≤ 1`. M3b turned `‖G‖ ≥ γQ` (`Q` the average derivative) into a bound in `R`
using `R ≤ 1`, which held from `0`. From `w₀` use instead `R − Q ≤ nRQ`, so
`Q ≥ R/(1 + nR(w₀))`, giving `R_{t+1} ≤ R_t − cR_t²` with `c = ηγ²/(4(1 + nR(w₀))²)`.

**M3c.6.** The potential `log R + γ‖w‖ + (4n+3)R` of M3b does not increase for any `w`
(its proof never used `R ≤ 1`). The margin bound `margin(w) ≥ −log R − log n − (const)` needs a
constant depending on `R(w₀)` in place of `n`. The rest is as in M3c.4.

## What M3c still does not do

No rate for the direction; no `ŵ log t + ρ(t)` description; step size still restricted; the
norm bound `‖z_i‖ ≤ 1` is still assumed; only two losses. See `README.md`, "Scope and novelty".
