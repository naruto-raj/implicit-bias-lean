# M3d: data of any size

Status: **statements reviewed and frozen (2026-12-09). All four statements proved (M3d.0 to M3d.3).** Statements:
[`src/ImplicitBias/Spec/M3d.lean`](../src/ImplicitBias/Spec/M3d.lean).

M3a, M3b and M3c assume the data are normalised, `‖z_i‖ ≤ 1`. M3d removes that assumption.
Notation as in `proof-M3c.md`.

## What is claimed

Let `‖z_i‖ ≤ B` for all `i`, on separable data, from any starting point `w₀`.

| | Statement |
|---|---|
| M3d.0 | Exponential loss, `η B² R(w₀) ≤ 1`: `R_t → 0` |
| M3d.1 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |
| M3d.2 | Logistic loss, `η B² ≤ 1`: `R_t → 0` |
| M3d.3 | …and `w_t ≠ 0` from some step on, with `w_t/‖w_t‖ → ū` |

With `B = 1` these are M3c.3 to M3c.6.

## Why the statements are true: rescaling

No new analysis is needed. Put `z'_i = z_i / B` and `w' = B w`. Then:

* `B > 0`: on separable data some `z_i ≠ 0`, and `‖z_i‖ ≤ B`;
* `‖z'_i‖ ≤ 1`;
* `⟨w', z'_i⟩ = ⟨w, z_i⟩`, so both losses satisfy `R_{z'}(B w) = R_z(w)`;
* the gradients satisfy `G_{z'}(B w) = G_z(w) / B`;
* hence gradient descent on `z` with step `η` from `w₀`, multiplied by `B`, **is** gradient
  descent on `z'` with step `η B²` from `B w₀`:
  `B (w − η G_z(w)) = B w − (η B²) G_{z'}(B w)`;
* `margin_{z'}(u) = margin_z(u) / B`, so `z` and `z'` have the same max-margin direction, and
  `z'` is separable when `z` is;
* `B w` and `w` have the same direction and vanish together.

So M3c.3 to M3c.6, applied to `z'` with step `η B²` from `B w₀`, give M3d.0 to M3d.3. The
step-size conditions of M3c become `η B² R(w₀) ≤ 1` and `η B² ≤ 1`.

## What M3d still does not do

The step size is still restricted. For the logistic loss the smoothness of the loss would
allow `η B² < 8` (the analogue of the condition `η < 2/β` in Soudry et al.); M3d proves
`η B² ≤ 1`. No rate for the direction; no `ŵ log t + ρ(t)` description; only two losses.
