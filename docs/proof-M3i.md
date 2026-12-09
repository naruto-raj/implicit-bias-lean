# M3i: explicit rates for the margin and the direction

Status: **statements reviewed and frozen (2026-12-09). All four statements proved (M3i.0 to M3i.3).** Statements:
[`src/ImplicitBias/Spec/M3i.lean`](../src/ImplicitBias/Spec/M3i.lean).

Setting of M3a and M3c.0: exponential loss, gradient descent from `0`, `‖z_i‖ ≤ 1`, separable
data, `0 < η ≤ 1`. `γ` is the maximal margin, `ū` its direction, `w_t` the iterates, `R_t` the
loss. Write `C = γ² log n + 3η` and `ℓ_t = log(1 + (ηγ²/4) t)`.

## What is claimed

| | Statement |
|---|---|
| M3i.0 | `γ² (γ‖w_t‖ - margin(w_t)) ≤ C` |
| M3i.1 | `ℓ_t ≤ ‖w_t‖` |
| M3i.2 | For `t ≥ 1`: `γ³ · ℓ_t · ‖w_t/‖w_t‖ - ū‖² ≤ 4C` |
| M3i.3 | For `t ≥ 1`: `γ² · ℓ_t · (γ - margin(w_t/‖w_t‖)) ≤ C` |

So the margin gap of the normalised iterate is `O(1/log t)`, and the distance of the direction
to `ū` is `O(1/√(log t))`.

## What is not claimed

* Soudry et al. (2018), Theorem 5, give `O(1/log t)` for the direction itself. M3i.2 bounds
  the square of the distance by `O(1/log t)`, which is weaker. Their rate needs the finer
  description `w_t = ŵ log t + ρ_t` with `ρ` bounded, which is not formalised here.
* Exponential loss from `0` only. No lower bounds.

## Why the statements are true (sketch)

Everything is a rearrangement of facts already proved for M3a and M3c.

**M3i.0.** M3a proves `γ‖w_t‖ - (log n + 3η/γ²) ≤ margin(w_t)` (the potential argument).
Multiply by `γ²`.

**M3i.1.** `exp(-‖w_t‖) ≤ R_t` (M3a) and `(1 + (ηγ²/4) t) R_t ≤ 1` (M3c.0) give
`1 + (ηγ²/4) t ≤ exp(‖w_t‖)`; take logarithms.

**M3i.3.** For `t ≥ 1`, `w_t ≠ 0`. The margin is positively homogeneous, so
`margin(w_t/‖w_t‖) ≥ margin(w_t)/‖w_t‖`, and by M3i.0
`γ² ‖w_t‖ (γ - margin(w_t/‖w_t‖)) ≤ C`. The factor `γ - margin(w_t/‖w_t‖)` is nonnegative
because `ū` has the largest margin on the unit sphere, so `‖w_t‖` may be replaced by the
smaller `ℓ_t` (M3i.1).

**M3i.2.** Lemma A of M3a: a unit vector `u` with `margin(u) ≥ γ - ε` has `γ‖u - ū‖² ≤ 4ε`.
With `u = w_t/‖w_t‖` and `ε = (C/γ²)/‖w_t‖`: `γ³ ‖w_t‖ ‖u - ū‖² ≤ 4C`; replace `‖w_t‖` by `ℓ_t`.

## Where the proofs are

`src/ImplicitBias/M3i/Rates.lean`, which uses the margin bound, the loss rate and Lemma A proved for
M3a and M3c. The setting is that of M3a, whose non-vacuity example is `src/ImplicitBias/M3a/NonVacuity.lean`.
