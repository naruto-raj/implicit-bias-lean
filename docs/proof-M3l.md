# M3l: `w(t) = ŵ log t + ρ(t)` with a bounded remainder

Status: **statements reviewed and frozen (2026-12-09). M3l.0 to M3l.4 proved.**
Statements: [`src/ImplicitBias/Spec/M3l.lean`](../src/ImplicitBias/Spec/M3l.lean). The Lean
proofs follow the plan below step by step; see "Lean proof" at the end.

Setting and notation of `proof-M3a.md`, `proof-M3i.md` and `proof-M3j.md`: exponential loss
`R(w) = (1/n) ∑ exp⟨w, z_i⟩`, gradient descent `w_t` from `0`, `‖z_i‖ ≤ 1`, separable data,
`0 < η ≤ 1`, max-margin direction `ū`, `γ = margin(ū)`, `0 < γ ≤ 1`. Write `r_t = R(w_t)`,
`a_t = ⟨w_t, ū⟩`, `ŵ = ū/γ`, and

    C = γ² log n + 3η,        B = γ² (log n + log 5 − log(ηγ²)) + 3η = C + γ² (log 5 − log(ηγ²)).

## What is claimed

| | Statement (all for `t ≥ 1`, except M3l.4) |
|---|---|
| M3l.0 | `γ² ≤ 5 t · r_t` |
| M3l.1 | `γ² · |γ a_t − log t| ≤ B` |
| M3l.2 | `γ² · |γ ‖w_t‖ − log t| ≤ B` |
| M3l.3 | With the certificate of M3j (weights `α`, constant `κ > 0`): `κγ² ‖γ w_t − (log t) ū‖ ≤ κB + 2C` |
| M3l.4 | `ŵ = ū/γ` has `−⟨ŵ, z_i⟩ ≥ 1` for all `i` and the smallest norm among such vectors |

M3l.3 is the description of Soudry et al. (2018), as we read it, in the non-degenerate case:
`γ w_t − (log t) ū = γ (w_t − ŵ log t)`, so `w_t = ŵ log t + ρ_t` with
`‖ρ_t‖ ≤ (κB + 2C)/(κγ³)`, and by M3l.4 `ŵ` is the hard-margin SVM solution.

M3l.0 to M3l.2 and M3l.4 hold for all separable data. Only M3l.3 needs non-degeneracy.

## The non-degeneracy condition (for the owner to review)

M3l.3 uses the hypothesis of M3j unchanged: weights `α_i ≥ 0` with `ū = −∑ α_i z_i`,
`α_i(−⟨ū, z_i⟩ − γ) = 0`, and a constant `κ > 0` with

    κ‖v‖ ≤ ∑ α_i |⟨v, z_i⟩|    for all v ⊥ ū.

* It is explicit and it is checked on the two-sample example (`κ = 1`).
* It is stronger than what the paper needs, as we read it. It quantifies over all `v` in the
  space, so it forces the samples with positive weight, together with `ū`, to span the whole
  space. Data lying in a proper subspace fail it even when nothing is degenerate inside that
  subspace.
* A weaker form (only `v` in the span of the data) would be closer to the paper. It would
  need M3j.1 to be re-proved under that weaker hypothesis, because the frozen M3j.1 has the
  strong form. **Question for the review:** keep the M3j form here (shorter; reuses M3j.1 as
  it is), or state the weaker form (a new orthogonal-part lemma first)? The draft keeps the
  M3j form.

## What is not claimed

* The remainder is bounded; nothing about its limit.
* Not the degenerate case (`‖ρ‖ = O(log log t)` in the paper), not general tail exponents,
  not other losses, not multi-class.
* Constants are not optimised.

## Plan of proof

Everything below uses only results already in the repository, plus elementary facts about
`exp` and `log`.

**Step 1 (loss cannot fall faster than `1/t`): `r_{t+1} ≥ r_t (1 − η r_t)`.** By
`exp b ≥ exp a + exp a · (b − a)` applied to each sample,
`r_{t+1} ≥ r_t − η ‖∇R(w_t)‖²`, and `‖∇R(w)‖ ≤ R(w)` because `‖z_i‖ ≤ 1`.

**Step 2 (M3l.0).** `r_1 ≥ e^{−1}`: `‖w_1‖ ≤ η ≤ 1` and `R(w) ≥ exp(−‖w‖)` (already proved).
For `t ≥ 1`, M3c.0 gives `η r_t ≤ 1/(1 + ηγ²/4)`, hence `1 − η r_t ≥ (ηγ²/4)/(1 + ηγ²/4)`.
Induction on `t ≥ 1` for `r_t · A_t ≥ γ²` with `A_t = γ² e + (4 + ηγ²)(t − 1)`: if
`x = r_t`, `xA_t ≥ γ²`, then

    r_{t+1} A_{t+1} ≥ x(1 − ηx)(A_t + 4 + ηγ²) ≥ γ²(1 − ηx) + x(1 − ηx)(4 + ηγ²) ≥ γ²,

because `(1 − ηx)(4 + ηγ²) ≥ ηγ²`. Finally `A_t ≤ 5t` since `γ² e ≤ 3` and `4 + ηγ² ≤ 5`.

**Step 3 (loss and margin).** For every `w`:
`exp(−margin(w)) / n ≤ R(w) ≤ exp(−margin(w))` (largest term; all terms). So

    −log R(w) − log n ≤ margin(w) ≤ −log R(w).

**Step 4 (margin, `γ a_t`, `γ‖w_t‖` agree up to a constant).**

    margin(w) ≤ γ⟨w, ū⟩ ≤ γ‖w‖    for every w,        γ‖w_t‖ ≤ margin(w_t) + C/γ².

First inequality: by M3k.0 there are weights with `ū = −∑ α_i z_i`, so
`⟨w, ū⟩ = ∑ α_i(−⟨w, z_i⟩) ≥ (∑ α_i) margin(w)`, and `(∑ α_i) γ = 1` (M3k.1). Second:
Cauchy–Schwarz. Third: M3i.0.

**Step 5 (M3l.1 and M3l.2).** Lower side, from Steps 3, 4 and M3c.0
(`r_t ≤ 1/(1 + ηγ²t/4) ≤ 4/(ηγ² t)`):

    γ‖w_t‖ ≥ γ a_t ≥ margin(w_t) ≥ −log r_t − log n ≥ log t + log(ηγ²) − log 4 − log n.

Upper side, from Steps 3, 4 and M3l.0 (`r_t ≥ γ²/(5t)`):

    γ a_t ≤ γ‖w_t‖ ≤ margin(w_t) + C/γ² ≤ −log r_t + C/γ² ≤ log t + log 5 − log γ² + C/γ².

Multiply by `γ²`; both sides are within `B` (use `η ≤ 1`, so `−log γ² ≤ −log(ηγ²)`).

**Step 6 (M3l.3).** Split

    γ w_t − (log t) ū = γ (w_t − a_t ū) + (γ a_t − log t) ū.

M3j.1 with M3k.1 gives `κγ² · γ‖w_t − a_t ū‖ ≤ 2C`; M3l.1 gives `κγ² |γ a_t − log t| ≤ κB`;
`‖ū‖ = 1`.

**Step 7 (M3l.4).** `−⟨ū/γ, z_i⟩ ≥ margin(ū)/γ = 1`. If `−⟨w, z_i⟩ ≥ 1` for all `i` then
`1 ≤ margin(w) ≤ γ‖w‖` (already proved: `margin_le_mul_norm`), so `‖w‖ ≥ 1/γ = ‖ū/γ‖`.

## Numerical check of the statements (not a proof)

`/sanity/m3l.py` on the assistant's side ran gradient descent for up to 300 000 steps on the
two-sample data (`η = 1, 0.5, 0.05`), a three-sample dataset and a small-margin dataset
(`γ ≈ 0.05`). In every run the left sides of M3l.0 to M3l.3 stayed below the right sides
(largest ratio 0.59).

## Where Mathlib lacks pieces

For M3l as drafted: nothing is missing. The plan needs `Real.add_one_le_exp`, monotonicity of
`Real.log`, `Real.log_mul`, and the nearest-point lemmas already used for M3k. The plan
avoids the paper's asymptotic analysis of `ρ(t)` on purpose.

For the later items of the road map, Mathlib has no ready-made pieces, as far as we could
find:

* general tail exponent: needs the paper's tail conditions and its comparison argument for
  `−ℓ'`; no library support, to be written from scratch;
* degenerate data with `‖ρ‖ = O(log log t)`: needs the paper's second-order decomposition of
  the support vectors (a nested sequence of max-margin problems). Nothing of that kind is in
  Mathlib;
* convergence of `ρ(t)` (its limit): not planned.

## Lean proof

* [`src/ImplicitBias/M3l/Loss.lean`](../src/ImplicitBias/M3l/Loss.lean): Steps 1 and 2,
  `m3l_0`.
* [`src/ImplicitBias/M3l/Growth.lean`](../src/ImplicitBias/M3l/Growth.lean): Steps 3 to 5,
  `m3l_1` and `m3l_2`.
* [`src/ImplicitBias/M3l/Remainder.lean`](../src/ImplicitBias/M3l/Remainder.lean): Steps 6
  and 7, `m3l_3` and `m3l_4`.
* [`src/ImplicitBias/M3l/NonVacuity.lean`](../src/ImplicitBias/M3l/NonVacuity.lean) and
  [`Example.lean`](../src/ImplicitBias/M3l/Example.lean): the hypotheses hold on the
  two-sample data (`κ = 1`, `η = 1`), and the five statements applied there.

The proofs did not deviate from the plan. The only Mathlib fact beyond those listed above is
`Real.exp_one_lt_three` (for `γ² e ≤ 3`).
