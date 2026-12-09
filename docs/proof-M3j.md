# M3j: the `1/log t` rate for the direction, with a dual certificate

Status: **statements reviewed and frozen (2026-12-09). All three statements proved (M3j.0 to M3j.2).** Statements:
[`src/ImplicitBias/Spec/M3j.lean`](../src/ImplicitBias/Spec/M3j.lean).

Setting and notation of `proof-M3i.md`: exponential loss from `0`, `‖z_i‖ ≤ 1`, `0 < η ≤ 1`,
`C = γ² log n + 3η`, `ℓ_t = log(1 + (ηγ²/4) t)`.

## The extra hypothesis

A *dual certificate* for the max-margin direction `ū`: weights `α_i ≥ 0` with

    ū = -∑ α_i z_i,      α_i (-⟨ū, z_i⟩ - γ) = 0 for all i,

and a constant `κ > 0` with `κ‖v‖ ≤ ∑ α_i |⟨v, z_i⟩|` for all `v ⊥ ū`. Write `A = ∑ α_i`.

## What is claimed

| | Statement |
|---|---|
| M3j.0 | A unit vector with weights satisfying the first two conditions is a max-margin direction |
| M3j.1 | With a certificate and `κ`: `κ γ² ‖w_t - ⟨w_t, ū⟩ ū‖ ≤ 2AC` for every `t` |
| M3j.2 | …and for `t ≥ 1`: `κ γ² · ℓ_t · ‖w_t/‖w_t‖ - ū‖ ≤ 4AC` |

So under the hypothesis the direction converges at rate `O(1/log t)`, the order of
Soudry et al. (2018), Theorem 5, and the part of `w_t` orthogonal to `ū` stays bounded.

## What is not claimed

* The hypothesis is a real restriction. Weights with the first two properties exist for all
  separable data (SVM duality), but that is not proved here; and `κ > 0` fails when the
  support vectors with positive weight miss a direction orthogonal to `ū`. The paper needs
  less (its result holds for almost all datasets).
* Not the description `w_t = ŵ log t + ρ_t`: only the boundedness of the orthogonal part.
* Exponential loss from `0` only. No lower bounds.

## Why the statements are true (sketch)

No dynamics is used beyond M3i.0 and M3i.1.

**M3j.0.** With `A = ∑ α_i`: `1 = ⟨ū, ū⟩ = ∑ α_i (-⟨ū, z_i⟩) = A · margin(ū)` by the second
condition. For `‖u‖ ≤ 1`: `A · margin(u) ≤ ∑ α_i (-⟨u, z_i⟩) = ⟨u, ū⟩ ≤ 1 = A · margin(ū)`.

**M3j.1.** Write `w = w_t`, `a = ⟨w, ū⟩`, `v = w - a ū`, `x_i = ⟨v, z_i⟩`. Then `⟨v, ū⟩ = 0`
and `∑ α_i x_i = -⟨v, ū⟩ = 0`. M3i.0 gives `γ‖w‖ - C/γ² ≤ margin(w) ≤ -⟨w, z_i⟩` for every
`i`. Multiply by `α_i ≥ 0` and use `-⟨w, z_i⟩ = -a⟨ū, z_i⟩ - x_i` and `α_i(-⟨ū, z_i⟩) = α_i γ`:

    α_i x_i ≤ α_i C/γ² - α_i γ (‖w‖ - a) ≤ α_i C/γ²,

since `a ≤ ‖w‖`. Hence `α_i |x_i| ≤ 2 α_i C/γ² - α_i x_i` (check `x_i ≥ 0` and `x_i < 0`
separately), and summing, `∑ α_i |x_i| ≤ 2AC/γ²`. The third condition gives `κ‖v‖ ≤ 2AC/γ²`.

**M3j.2.** `a ≥ 0` (M3a), so `‖w‖ ≤ a + ‖v‖` and
`‖w - ‖w‖ ū‖ ≤ ‖v‖ + (‖w‖ - a) ≤ 2‖v‖`. Dividing by `‖w‖`: `‖w‖ · ‖w/‖w‖ - ū‖ ≤ 2‖v‖`, and
`ℓ_t ≤ ‖w‖` (M3i.1).

## Numerical check (not a proof)

Checked on two small datasets in the plane with explicit certificates (two and three support
vectors), `t` up to 200000.

## Where the proofs are

`src/ImplicitBias/M3j/`: `Certificate.lean` (M3j.0), `Ray.lean` (M3j.1, M3j.2) and
`NonVacuity.lean`, which checks the hypotheses on the two samples `(-1, 0)`, `(0, -1)` with
`ū = (1, 1)/√2`, weights `(1/√2, 1/√2)` and `κ = 1`, and applies the three statements there.
