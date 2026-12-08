# M3b: paper proof for the logistic loss (matches the Lean proof)

Status: **formalized.** Every statement of `src/ImplicitBias/Spec/M3b.lean` (M3b.0 to M3b.2, frozen
2026-12-08, see `docs/REVIEW.md`) has a proof checked by Lean 4 + Mathlib; `src/ImplicitBias/Check.lean`
ties proofs to the frozen statements and `src/ImplicitBias/Audit.lean` prints the axioms used (only
`propext`, `Classical.choice`, `Quot.sound`). Lean files: `M3b/Loss.lean` (four facts, Lemmas B′ and C′),
`M3b/Descent.lean` (Steps 1 to 3), `M3b/Direction.lean` (Steps 4 to 8), `M3b/Gradient.lean` (M3b.0).
The argument follows the M3a proof (`docs/proof-M3a.md`) step for step; what changes is listed in
"What is new". It has not been compared line by line with the literature and no claim is made that
the argument is new.

## Setting

As in M3a: `V` finite-dimensional, `n ≥ 1`, signed data `z_i = -y_i x_i` with `‖z_i‖ ≤ 1`,
separable, margin `m(w) = min_i (-⟨w, z_i⟩)`, max-margin direction `ū` with `γ = m(ū) > 0`
(exists and is unique by M3a.1). Write `s_i = ⟨w, z_i⟩`.

* Per-sample loss `ℓ(s) = ln(1 + e^s)` and its derivative `σ(s) = e^s / (1 + e^s) ∈ (0, 1)`.
* Loss `R(w) = (1/n) Σ ℓ(s_i)`, gradient `G(w) = (1/n) Σ σ(s_i) z_i`.
* New quantity: `Q(w) = (1/n) Σ σ(s_i)`, the average derivative. For the exponential loss `Q = R`;
  for the logistic loss they differ, and controlling the difference is the new work.
* Gradient descent: `w_0 = 0`, `w_{t+1} = w_t - η G(w_t)`, `0 < η ≤ 1`. `R_0 = ln 2`.

## Theorem

* (M3b.0) `G` is the gradient of `R`.
* (M3b.1) `R_t → 0`.
* (M3b.2) `w_t ≠ 0` for every `t ≥ 1`, and `w_t / ‖w_t‖ → ū`.

## Four facts about one sample

For every real `s`:

1. `σ(s) ≤ ℓ(s)`.  (`ln(1+y) ≥ y/(1+y)` with `y = e^s`.)
2. `ℓ(s) - σ(s) ≤ ℓ(s) σ(s)`.  (Equivalent to `ℓ(s) ≤ e^s`, i.e. `ln(1+y) ≤ y`.)
3. `e^s ≤ ℓ(s) e^{ℓ(s)}`.  (This is fact 1, since `e^{ℓ(s)} = 1 + e^s`.)
4. For `|δ| ≤ 1`: `ℓ(s+δ) ≤ ℓ(s) + σ(s) (δ + (3/4) δ²)`.
   (`ℓ(s+δ) - ℓ(s) = ln(1 + σ(s)(e^δ - 1)) ≤ σ(s)(e^δ - 1)`, then `e^δ ≤ 1 + δ + (3/4)δ²`,
   the bound already proved for M3a.)

## Lemma B' (estimates for the loss)

For all `w`, `u`:

1. `R(w) > 0`, `0 < Q(w) < 1`, `R(0) = ln 2 ≤ 1`.
2. `‖G(w)‖ ≤ Q(w)`.
3. `m(u) Q(w) ≤ -⟨u, G(w)⟩`; in particular `γ Q(w) ≤ ‖G(w)‖`, and so `γ ≤ 1`.
4. `Q(w) ≤ R(w)`.  (Fact 1.)
5. If `R(w) ≤ 1`: each `ℓ(s_i) ≤ n R(w) ≤ n`, hence `R - Q ≤ n R Q` and `R ≤ (1 + n) Q`.  (Fact 2.)
6. If `R(w) ≤ 1`: `m(w) ≥ -ln R(w) - ln n - n`.  (Fact 3: `e^{s_i} ≤ n R e^{n}`.)
7. `R(w) ≥ e^{-‖w‖} / 2`.  (`ℓ` is increasing, `s_i ≥ -‖w‖`, and fact 1 at `-‖w‖`.)

## Lemma C' (smoothness)

For `‖v‖ ≤ 1`:  `R(w+v) ≤ R(w) + ⟨G(w), v⟩ + (3/4) ‖v‖² Q(w)`.  (Fact 4, averaged.)

## Proof of M3b.1

**Step 1.** `‖ηG‖ ≤ ηQ < 1` always, so Lemma C' with `v = -ηG` gives, with no condition on `R`,

    R(w - ηG) ≤ R - η‖G‖² + (3/4) η²‖G‖² Q ≤ R - (η/4)‖G‖².

**Step 2.** So `R_t ≤ R_0 ≤ 1` for all `t`, and by Lemma B'.3 and B'.5
`R_{t+1} ≤ R_t - c R_t²` with `c = ηγ² / (4 (n+1)²) ≤ 1`.

**Step 3.** `(1 + ct) R_t ≤ 1` by the same induction as in M3a. Hence `R_t → 0`. ∎

## Proof of M3b.2

**Step 4 (potential).** With `A = 4n + 3`, for all `t`:

    ln R_t + γ‖w_t‖ + A R_t ≤ ln R_0 + A R_0 ≤ A.

For the step write `R, R', Q, g = ‖G_t‖`. Multiply the increase by `Q R > 0`:

* `Q · R (ln R' - ln R) ≤ Q (R' - R) ≤ -ηg² Q + (3/4) η² g² Q²`;
* `R · γQ (‖w_{t+1}‖ - ‖w_t‖) ≤ R · g · ηg = η g² R`  (Lemma B'.3);
* `A · Q R (R' - R) ≤ -(A/4) η g² Q R`  (Step 1).

The sum is at most `ηg² (R - Q) + (3/4) η² g² Q² - (A/4) η g² Q R`
`≤ η g² Q R (n + 3/4 - A/4) = 0`, using `R - Q ≤ n R Q`, `Q ≤ R` and `η ≤ 1`.

**Step 5 (margin of the iterates).** Step 4 and Lemma B'.6:

    m(w_t) ≥ γ‖w_t‖ - C,   C = A + ln n + n = 5n + 3 + ln n.

**Step 6.** `⟨ū, w_{t+1}⟩ ≥ ⟨ū, w_t⟩ + ηγ Q_t`, so `w_t ≠ 0` for `t ≥ 1`.

**Step 7.** `e^{-‖w_t‖} ≤ 2 R_t → 0`, so `‖w_t‖ → ∞`.

**Step 8.** As in M3a: `m(u_t) ≥ γ - C/‖w_t‖`, and Lemma A gives `γ‖u_t - ū‖² ≤ 4C/‖w_t‖ → 0`. ∎

## What is new compared with M3a

* The pair `(R, Q)` replaces `R` alone; facts 1 and 2 control the gap (Lemma B'.4, B'.5).
* The potential has no powers of `γ`, and its constant `A = 4n + 3` grows with `n`. That makes
  `C` large, which is harmless for convergence but makes the on-paper rate weak.
* No two-phase argument was needed: `R_0 = ln 2 ≤ 1` already puts the run in the regime where
  Lemma B'.5 holds.
* Reused unchanged from M3a: margin lemmas, Lemma A, existence and uniqueness of `ū`, the rate
  induction, and the final ε–N argument.

## Numerical check (2026-12-08)

`ℓ`-fact 4 on 200 000 random `(s, δ)`; and, on six random separable datasets (`n` from 5 to 30,
`η ∈ {1, 0.7, 0.3, 0.05}`, 20 000 steps each), Lemma B'.2 to B'.7 and Steps 1 to 5 and 8 at every
step. All held. The reference `ū`, `γ` came from an approximate solver, so `γ` was slightly
under-estimated, which makes those checks slightly weaker than the real statements.
