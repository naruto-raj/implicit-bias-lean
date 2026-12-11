# M3k: existence of the dual certificate

Status: **statements reviewed and frozen (2026-12-09). M3k.0 and M3k.1 proved.** Statements:
[`src/ImplicitBias/Spec/M3k.lean`](../src/ImplicitBias/Spec/M3k.lean).

Notation of `proof-M3a.md`: samples `z_i`, margin `margin(u) = min_i -⟨u, z_i⟩`, `ū` a
max-margin direction, `γ = margin(ū) > 0` on separable data.

## What is claimed

| | Statement |
|---|---|
| M3k.0 | On separable data there are weights `α_i ≥ 0` with `ū = -∑ α_i z_i` and `α_i(-⟨ū, z_i⟩ - γ) = 0` for all `i` |
| M3k.1 | Any such weights (for a unit vector `ū`) satisfy `(∑ α_i) γ = 1` |

M3k.0 is duality for the hard-margin SVM problem, written for the unit-norm formulation used
in this repository. Its conclusion is the weight part of the hypothesis of M3j.

## What is not claimed

* Existence only: no uniqueness, and no claim that every sample at margin `γ` has a positive
  weight.
* The constant `κ > 0` of M3j is still a hypothesis there. It refers to the weights and can
  fail.
* Nothing about gradient descent.

## Why the statements are true

**M3k.1** is already proved inside M3j (`sum_mul_margin_cert`): take the inner product of
`ū = -∑ α_i z_i` with `ū` and use the second condition.

**M3k.0.** Let

    P = { ∑ λ_i (-z_i) : λ_i ≥ 0, ∑ λ_i = 1 }

(all samples, not only the support vectors). `P` is nonempty, convex and compact: the image
of the standard simplex under a linear map. Let `p = ∑ λ_i (-z_i)` be the point of `P` of
smallest norm, that is, the point of `P` nearest to `0`.

1. The characterisation of the nearest point in a convex set gives `⟨p, q - p⟩ ≥ 0` for all
   `q ∈ P`. With `q = -z_i`: `-⟨p, z_i⟩ ≥ ‖p‖²` for every `i`.
2. `γ ≤ ⟨ū, p⟩`, because `⟨ū, p⟩ = ∑ λ_i (-⟨ū, z_i⟩)` is an average of numbers `≥ γ`.
3. `⟨ū, p⟩ ≤ ‖p‖` (Cauchy–Schwarz, `‖ū‖ = 1`). So `‖p‖ ≥ γ > 0`.
4. `‖p‖ ≤ γ`: by step 1 the unit vector `p/‖p‖` has margin at least `‖p‖`, and `ū` has the
   largest margin on the unit ball.

So `⟨ū, p⟩ = ‖p‖ = γ`, and then `‖p - γū‖² = ‖p‖² - 2γ⟨ū, p⟩ + γ² = 0`, i.e. `p = γ ū`.
Put `α = λ/γ`. Then `α_i ≥ 0` and `ū = p/γ = -∑ α_i z_i`. For the second condition,

    ∑ λ_i (-⟨ū, z_i⟩ - γ) = ⟨ū, p⟩ - γ = 0

and every term is `≥ 0`, so every term is `0`.

This is shorter than the route in the first draft of this note (nearest point to `γū` in the
hull of the support vectors, then a perturbation argument); the statements are unchanged.
The argument does not use finite dimension.

## Lean proof

[`src/ImplicitBias/M3k/Duality.lean`](../src/ImplicitBias/M3k/Duality.lean): `m3k_0`, `m3k_1`.
Mathlib pieces used: `isCompact_stdSimplex`, `convex_stdSimplex` (both marked deprecated in
the pinned Mathlib, still available), `IsCompact.isComplete`,
`exists_norm_eq_iInf_of_complete_convex` (nearest point in a complete convex set) and
`norm_eq_iInf_iff_real_inner_le_zero` (its characterisation). No Farkas lemma or
cone-closedness result is needed.

## Corollary (not a new specification)

[`src/ImplicitBias/M3k/Corollary.lean`](../src/ImplicitBias/M3k/Corollary.lean) combines
M3k with M3j.2. Write `C = γ² log n + 3η` and `ℓ_t = log(1 + ηγ²t/4)`.

* `direction_rate_of_cert`: under the hypotheses of M3j.2,
  `κ γ³ ℓ_t ‖w_t/‖w_t‖ - ū‖ ≤ 4C`. This is M3j.2 multiplied by `γ`, with `(∑ α_i) γ = 1`
  from M3k.1; the sum of the weights no longer appears.
* `exists_cert_direction_rate`: on separable data with `‖z_i‖ ≤ 1` and `0 < η ≤ 1` there
  are weights `α` forming a certificate (M3k.0) such that the bound above holds for every
  `κ > 0` with `κ‖v‖ ≤ ∑ α_i |⟨v, z_i⟩|` for all `v ⊥ ū`.

So the weights are no longer an assumption. The constant `κ` still is: it is stated for the
weights that M3k.0 provides, and it can fail to exist.

## Non-vacuity

[`src/ImplicitBias/M3k/NonVacuity.lean`](../src/ImplicitBias/M3k/NonVacuity.lean): on the
two samples `z_0 = (-1, 0)`, `z_1 = (0, -1)` the hypotheses of M3k.0 hold, its conclusion is
realised by the weights `(1/√2, 1/√2)`, M3k.1 reads `(2/√2)(1/√2) = 1`, and the corollary
applies with `κ = 1`, `η = 1`.
