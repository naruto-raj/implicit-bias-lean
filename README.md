# Implicit bias of gradient descent, formalized in Lean 4

Gradient descent is never told to prefer simple solutions, yet it does. This repository proves two
classical instances of that fact in Lean 4 + Mathlib, with every statement checked by Lean's kernel.

**1. Least squares (M1).** With more unknowns than equations there are infinitely many exact fits.
Gradient descent started at `0` converges to the one with the **smallest norm**, for every step
size with `η L < 2`, and at the exact linear rate `(1 − ημ)ᵏ` when `η L ≤ 1`.

**2. Separable classification (M3a, main result).** Gradient descent from `w₀ = 0` with constant
step `0 < η ≤ 1` on the exponential loss, over linearly separable data with `‖xᵢ‖ ≤ 1`, drives the
loss to `0` and converges **in direction** to the ℓ₂ max-margin (hard-margin SVM) separator, for
**every** separable dataset.

A 73-second visual explanation is in [`docs/explainer.mp4`](docs/explainer.mp4).

## The statements

All statements live in [`src/ImplicitBias/Spec/`](src/ImplicitBias/Spec/) as `Prop` definitions,
separate from their proofs. They were reviewed and frozen by a human before any proof was written
([`docs/REVIEW.md`](docs/REVIEW.md) records each file's SHA-256 at freeze).

| | Statement |
|---|---|
| M1.0 | Least-squares solutions (normal equations) are exactly the minimisers of `‖Xθ − y‖` |
| M1.1 | Exactly one least-squares solution is orthogonal to `ker X` |
| M1.2 | That solution has strictly the smallest norm among all least-squares solutions |
| M1.3 | From `0`, every gradient-descent iterate lies in `(ker X)ᗮ` |
| M1.4 | If `‖X‖² ≤ L`, `ηL ≤ 1` and `μ‖v‖² ≤ ‖Xv‖²` on `(ker X)ᗮ`, the error is at most `(1 − ημ)ᵏ ‖θ*‖` |
| M1.5 | For every `0 < η` with `ηL < 2`, gradient descent from `0` converges to the minimum-norm solution |
| M3a.0 | The written-out gradient of the exponential loss is its gradient |
| M3a.1 | On separable data the max-margin direction `ū` exists and is unique |
| M3a.2 | Under the hypotheses above, the loss along gradient descent tends to `0` |
| M3a.3 | …and `w_t ≠ 0` for `t ≥ 1`, with `w_t / ‖w_t‖ → ū` |

## How to check it

```
cd src
lake exe cache get    # one-time Mathlib download, about 5 GB
lake build
```

* [`src/ImplicitBias/Check.lean`](src/ImplicitBias/Check.lean) has one `example` per statement,
  `example : M3a_3 z := m3a_3 z` and so on, so the build fails if a proof stops matching its
  frozen statement.
* [`src/ImplicitBias/Audit.lean`](src/ImplicitBias/Audit.lean) runs `#print axioms` on every main
  theorem. The build log shows only `propext`, `Classical.choice` and `Quot.sound`: no `sorry`,
  no added axioms.
* Non-vacuity: [`M1/NonVacuity.lean`](src/ImplicitBias/M1/NonVacuity.lean) and
  [`M3a/NonVacuity.lean`](src/ImplicitBias/M3a/NonVacuity.lean) exhibit concrete data satisfying
  every hypothesis, so neither theorem is true merely because its assumptions contradict each other.
* Hypotheses avoid division-by-zero junk values (`η * L ≤ 1`, not `η ≤ 1 / L`; `n ≠ 0` for averages).

## Explanations

* [`docs/proof-M1.md`](docs/proof-M1.md): the least-squares argument, following the Lean proof.
* [`docs/proof-M3a.md`](docs/proof-M3a.md): the max-margin argument, following the Lean proof.
* [`docs/explainer.mp4`](docs/explainer.mp4): both results animated, from real simulations.

## Scope and novelty

* **M1 is classical** (the Landweber iteration); it is here as groundwork. More general results
  exist in other formal libraries (AutoIP; Tau Ceti has a finite-dimensional Moore–Penrose inverse;
  optlib proves linear rates for strongly convex functions).
* **M3a is not the full theorem of Soudry et al. (2018):** exponential loss only, initialisation at
  `0`, `‖xᵢ‖ ≤ 1` (a normalisation: rescaling the data does not change `ū`), and no rate or
  `ŵ log t + ρ(t)` characterisation. The argument is in the spirit of Soudry et al. and of Ji and
  Telgarsky (ALT 2021), but was not derived from or compared line by line with their papers.
* To our knowledge this is the first machine-checked proof of directional convergence to the
  max-margin solution, based on a literature and code search on 2026-12-08 (including Tau Ceti,
  `openai/math` and `facebookresearch/atlas-lean`; the last lists the logistic-loss version as an
  open roadmap item).

Related formal work: optlib, the Isabelle AFP entry *First-Order Methods for Smooth Convex
Optimization*, AutoIP, Tau Ceti, atlas-lean, lean-rademacher, NTK-Lean.

## Layout

```
src/ImplicitBias/Spec/    frozen statements (no proofs)
src/ImplicitBias/M1/      least-squares proofs
src/ImplicitBias/M3a/     max-margin proofs
src/ImplicitBias/Check.lean, Audit.lean
docs/                     paper proofs, statement review log, explainer video
```

## Authorship and AI use

Maintained by Naveen Raj Govindaraj, who chose the project and reviewed and froze every statement in
`src/ImplicitBias/Spec/`.

The Lean proofs, the paper proofs in `docs/` and most of this README were drafted with an AI
assistant (Claude, by Anthropic). Each proof was accepted only after a full `lake build`, so their
correctness rests on Lean's kernel, not on the assistant or the maintainer. The proofs have not been
reviewed line by line by a human; the statements have.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
