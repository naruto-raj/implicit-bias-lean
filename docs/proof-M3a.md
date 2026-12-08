# M3a: paper proof (matches the Lean proof)

Status: **formalized.** Every statement of `src/ImplicitBias/Spec/M3a.lean` (M3a.0 to M3a.3)
has a proof checked by Lean 4 + Mathlib; `src/ImplicitBias/Check.lean` ties proofs to the
frozen statements and `src/ImplicitBias/Audit.lean` prints the axioms used (only `propext`,
`Classical.choice`, `Quot.sound`). This document is the human-readable version of that proof.

The argument is self-contained and elementary. It is in the spirit of the margin analyses of
Soudry et al. and Ji and Telgarsky, but it has **not** been compared line by line with their
papers, and no claim is made that the argument itself is new.

## Setting

* `V` is a finite-dimensional real inner product space, `n ≥ 1`.
* Data `x_1..x_n ∈ V`, labels `y_i ∈ {±1}`. Write `z_i = -y_i x_i`. Assume `‖z_i‖ ≤ 1`.
* Separable: there is `u` with `⟨u, z_i⟩ < 0` for all `i`.
* Margin of `w`: `m(w) = min_i (-⟨w, z_i⟩)`. It is concave, continuous, and `m(c w) ≥ c m(w)` for `c ≥ 0`.
* A max-margin direction is a unit vector `ū` with `m(u) ≤ m(ū)` whenever `‖u‖ ≤ 1`. Put `γ = m(ū)`.
* Loss `R(w) = (1/n) Σ_i exp⟨w, z_i⟩`, gradient `G(w) = (1/n) Σ_i exp⟨w, z_i⟩ z_i`.
* Gradient descent: `w_0 = 0`, `w_{t+1} = w_t - η G(w_t)`, with `0 < η ≤ 1`.
  Write `R_t = R(w_t)`, `G_t = G(w_t)`.

## Theorem

* (M3a.0) `G` is the gradient of `R`.
* (M3a.1) On separable data there is exactly one max-margin direction `ū`.
* (M3a.2) `R_t → 0`.
* (M3a.3) `w_t ≠ 0` for every `t ≥ 1`, and `w_t / ‖w_t‖ → ū`.

No rate is part of the formal statement. Nothing beyond separability and `‖z_i‖ ≤ 1` is assumed.

## Lemma A (near-optimal margin forces near-optimal direction)

If `‖u‖ = 1` and `m(u) ≥ γ - ε` with `ε ≥ 0`, then `γ ‖u - ū‖² ≤ 4ε`.

*Proof.* By concavity `m(u+ū) ≥ 2γ - ε`, and `m(u+ū) ≤ γ‖u+ū‖`. So `γ‖u+ū‖ ≥ 2γ - ε`.
If `ε ≤ 2γ`, squaring and the parallelogram law `‖u-ū‖² = 4 - ‖u+ū‖²` give the claim; if
`ε > 2γ` it follows from `‖u-ū‖² ≤ 4`. ∎

With `ε = 0` and `γ > 0` this gives uniqueness in M3a.1. Existence: `m` is continuous, the unit
ball is compact, and separability gives a point of positive margin, so the maximiser has norm
one and `γ > 0`. (Lean: `Margin.lean`, `MaxMargin.lean`, `LemmaA.lean`, `Existence.lean`.)

## Lemma B (basic estimates for the loss)

For all `w`, `u` (Lean: `Loss.lean`):

1. `R(w) > 0` and `R(0) = 1`.
2. `‖G(w)‖ ≤ R(w)`  (triangle inequality and `‖z_i‖ ≤ 1`).
3. `m(u) R(w) ≤ -⟨u, G(w)⟩`; in particular `γ R(w) ≤ ‖G(w)‖`, and so `γ ≤ 1`.
4. `-ln(n R(w)) ≤ m(w)`  (each term of the sum is at most the sum).
5. `exp(-‖w‖) ≤ R(w)`  (each exponent is at least `-‖w‖`).

## Lemma C (smoothness)

For `‖v‖ ≤ 1`:  `R(w+v) ≤ R(w) + ⟨G(w), v⟩ + (3/4) ‖v‖² R(w)`.

*Proof.* `exp s ≤ 1 + s + (3/4) s²` for `|s| ≤ 1` (Taylor bound; Mathlib `Real.exp_bound`).
Apply it with `s = ⟨v, z_i⟩`, multiply by `exp⟨w, z_i⟩`, and average. ∎

## Proof of M3a.2 (Lean: `Descent.lean`)

**Step 1 (one step).** If `R(w) ≤ 1` then `‖ηG(w)‖ ≤ ηR(w) ≤ 1`, so Lemma C with `v = -ηG(w)` gives

    R(w - ηG) ≤ R - η‖G‖² + (3/4) η²‖G‖² R ≤ R - (η/4)‖G‖².

**Step 2.** By induction `R_t ≤ 1` for all `t`. With Lemma B.3, `R_{t+1} ≤ R_t - c R_t²` where
`c = ηγ²/4 ≤ 1`.

**Step 3 (rate).** `(1 + ct) R_t ≤ 1` for all `t`. Induction, using the identity
`1 - (a + c)(R - cR²) = (1 - aR)(1 - cR) + (cR)²` with `a = 1 + ct`. Hence `R_t → 0`. ∎

## Proof of M3a.3 (Lean: `Direction.lean`)

**Step 4 (potential).** For all `t`:

    γ² ln R_t + γ³ ‖w_t‖ + 3η R_t ≤ 3η.

At `t = 0` both sides are `3η`. For the step write `R = R_t`, `R' = R_{t+1}`, `g = ‖G_t‖`.
Multiply the increase of the left side by `R > 0` and bound the three parts:

* `R (ln R' - ln R) ≤ R' - R ≤ -ηg² + (3/4)η²g²R`  (`ln x ≤ x - 1`, then Step 1, first form);
* `γ R (‖w_{t+1}‖ - ‖w_t‖) ≤ γ R η g ≤ η g²`  (triangle inequality, then Lemma B.3);
* `3η R (R' - R) ≤ -(3/4) η² g² R`  (Step 1, second form).

With the weights `γ²`, `γ²`, `1` the sum is at most `(3/4) η² g² R (γ² - 1) ≤ 0`.

**Step 5 (margin of the iterates).** Dividing Step 4 by `γ²` and using Lemma B.4:

    m(w_t) ≥ γ‖w_t‖ - C,   C = ln n + 3η/γ².

**Step 6 (iterates are nonzero).** By Lemma B.3, `⟨ū, w_{t+1}⟩ ≥ ⟨ū, w_t⟩ + ηγR_t`. So
`⟨ū, w_t⟩ > 0`, hence `w_t ≠ 0`, for `t ≥ 1`.

**Step 7 (norm grows).** Lemma B.5 gives `exp(-‖w_t‖) ≤ R_t → 0`, so `‖w_t‖ → ∞`.

**Step 8 (conclusion).** For `w_t ≠ 0` put `u_t = w_t/‖w_t‖`. Step 5 gives
`m(u_t) ≥ γ - C/‖w_t‖`, and Lemma A gives `γ ‖u_t - ū‖² ≤ 4C/‖w_t‖ → 0`. ∎

## Remarks

* `η ≤ 1` and `w_0 = 0` are used to get `R_0 = 1` and `ηR_t ≤ 1`.
* Steps 3, 7 and 8 together give the explicit bound
  `‖u_t - ū‖² ≤ 4C / (γ ln(1 + ct))` for `t ≥ 1`. This is on paper only: the frozen Lean
  statement M3a.3 asserts convergence without a rate.
* The conclusion is stated in Lean as `Tendsto (fun t => (‖w t‖)⁻¹ • w t) atTop (𝓝 ū)` together
  with `∀ t ≥ 1, w t ≠ 0`, so no division by zero is hidden.
* Non-vacuity witness (Lean: `M3a/NonVacuity.lean`): `n = 2`, `V = ℝ²`, `z_1 = (-1, 0)`,
  `z_2 = (0, -1)`.

## Numerical check (2026-12-08)

Before formalization, the inequalities of Lemmas B and C and Steps 1 to 5 were checked on six
random separable datasets over 20 000 gradient steps each; all held at every step. This was
only a sanity check of the plan; the Lean proof is what establishes the result.
