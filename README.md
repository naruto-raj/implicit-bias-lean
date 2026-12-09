# Implicit bias of gradient descent, formalized in Lean 4

Gradient descent is never told to prefer simple solutions, yet it does. This repository proves two
classical instances of that fact in Lean 4 + Mathlib, with every statement checked by Lean's kernel.

**1. Least squares (M1).** With more unknowns than equations there are infinitely many exact fits.
Gradient descent started at `0` converges to the one with the **smallest norm**, for every step
size with `η L < 2`, and at the exact linear rate `(1 − ημ)ᵏ` when `η L ≤ 1`.

**2. Separable classification (M3a to M3f, main result).** Gradient descent with a constant step on
the exponential loss or the logistic loss, over linearly separable data, drives the loss to `0` and
converges **in direction** to the ℓ₂ max-margin (hard-margin SVM) separator, for **every** separable
dataset and from **any** starting point `w₀`. The step size must satisfy `η L < 8` for the logistic
loss (M3f), where `L` bounds the second moments of the data (`L = B²` works if `‖xᵢ‖ ≤ B`), and
`η B² R(w₀) ≤ 1` for the exponential loss (M3d), where `R(w₀)` is the starting loss. For normalised
data (`B = 1`) started at `0` with `0 < η ≤ 1` (M3a, M3b), the loss is at most `1 / (1 + ct)` with an
explicit constant `c` (M3c).
M3g states the same conclusion once for a class of losses with an exponential tail, which contains
both losses and their sums, from a starting point where the loss is already small (see Scope).
M3h removes that starting condition for losses in the class that are also smooth on the whole line
(step `η β < 2`). It adds nothing for the exponential loss, which is not smooth, or for the logistic
loss, which M3e and M3f already cover; its new content is other smooth losses, from any start.
M3i gives explicit rates in the setting of M3a (exponential loss from `0`): the margin gap of the
normalised iterate is `O(1 / log t)`, and the distance of the direction to the max-margin direction is
`O(1 / √(log t))`, which is weaker than the `O(1 / log t)` of Soudry et al.
M3j reaches `O(1 / log t)` for the direction in the same setting, under an extra hypothesis on the
data (a dual certificate whose support vectors see every direction orthogonal to the max-margin
direction), and shows that the part of the iterate orthogonal to the max-margin direction stays
bounded.

A 99-second visual explanation (also in [`docs/explainer.mp4`](docs/explainer.mp4)):

https://github.com/user-attachments/assets/5af7f2af-fb9d-43d4-8a24-9bde416c25af

## The statements

All statements live in [`src/ImplicitBias/Spec/`](src/ImplicitBias/Spec/) as `Prop` definitions,
separate from their proofs. They were reviewed and frozen by a human before any proof was written
([`docs/REVIEW.md`](docs/REVIEW.md) records each file's SHA-256 at freeze).
One exception: for M3h the proofs were written against the reviewed draft, and the file was frozen
afterwards, unchanged.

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
| M3b.0 | The written-out gradient of the logistic loss is its gradient |
| M3b.1 | Under the same hypotheses, the logistic loss along gradient descent tends to `0` |
| M3b.2 | …and `w_t ≠ 0` for `t ≥ 1`, with `w_t / ‖w_t‖ → ū`, for the logistic loss |
| M3c.0 | Exponential loss from `0`: `(1 + (ηγ²/4)·t) · R(w_t) ≤ 1`, with `γ` the maximal margin |
| M3c.1 | Logistic loss from `0`: `(1 + (ηγ²/(4(1+n)²))·t) · R(w_t) ≤ 1` |
| M3c.2 | Gradient descent "from `w₀`", started at `0`, is the gradient descent of M3a and M3b |
| M3c.3 | Exponential loss from any `w₀`, if `η · R(w₀) ≤ 1`: the loss tends to `0` |
| M3c.4 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3c.5 | Logistic loss from any `w₀`, if `0 < η ≤ 1`: the loss tends to `0` |
| M3c.6 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3d.0 | Exponential loss, data with `‖xᵢ‖ ≤ B`, any `w₀`, if `η · B² · R(w₀) ≤ 1`: the loss tends to `0` |
| M3d.1 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3d.2 | Logistic loss, data with `‖xᵢ‖ ≤ B`, any `w₀`, if `η · B² ≤ 1`: the loss tends to `0` |
| M3d.3 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3e.0 | Logistic loss, data with `‖xᵢ‖ ≤ B`, any `w₀`, if `η · B² · R(w₀) ≤ 1`: the loss tends to `0` |
| M3e.1 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3e.2 | Logistic loss, data with `‖xᵢ‖ ≤ B`, any `w₀`, if `η · B² < 8`: the loss tends to `0` |
| M3e.3 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3f.0 | Logistic loss, any `w₀`, if `(1/n) ∑ᵢ ⟨v, xᵢ⟩² ≤ L‖v‖²` for all `v` and `η · L < 8`: the loss tends to `0` |
| M3f.1 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3f.2 | If `‖xᵢ‖ ≤ B` for all `i`, then `L = B²` satisfies the condition of M3f.0 |
| M3g.0 | Any loss in the class `IsTailLoss` (constants `a`, `c`, `K`), `‖xᵢ‖ ≤ 1`, a start with `2cn·R(w₀) ≤ 1`, a step with `2η·R(w₀) ≤ 1` and `8Kη·R(w₀) ≤ 3`: the loss tends to `0` |
| M3g.1 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3g.2 | The exponential loss is in the class, with `(a, c, K) = (1, 0, 1)` |
| M3g.3 | The logistic loss is in the class, with `(a, c, K) = (1/2, 1, 1)` |
| M3g.4 | The class is closed under sums |
| M3g.5 | For the exponential and logistic losses, the general loss and iteration are those of M3a to M3c |
| M3h.0 | Any loss in the class that is also smooth on the whole line (`φ(s+δ) ≤ φ(s) + φ'(s)δ + (β/2)δ²`, `β ≥ 0`), `‖xᵢ‖ ≤ 1`, any `w₀`, if `η · β < 2`: the loss tends to `0` |
| M3h.1 | …and `w_t ≠ 0` from some step on, with `w_t / ‖w_t‖ → ū` |
| M3h.2 | The logistic loss is smooth on the whole line with `β = 1/4` |
| M3h.3 | The smoothness condition is closed under sums, with `β₁ + β₂` |
| M3i.0 | Exponential loss from `0`, `‖xᵢ‖ ≤ 1`, `0 < η ≤ 1`: `γ²(γ‖w_t‖ − margin(w_t)) ≤ γ² log n + 3η` |
| M3i.1 | …and `log(1 + (ηγ²/4)·t) ≤ ‖w_t‖` |
| M3i.2 | …and for `t ≥ 1`: `γ³ · log(1 + (ηγ²/4)·t) · ‖w_t/‖w_t‖ − ū‖² ≤ 4(γ² log n + 3η)` |
| M3i.3 | …and for `t ≥ 1`: `γ² · log(1 + (ηγ²/4)·t) · (γ − margin(w_t/‖w_t‖)) ≤ γ² log n + 3η` |
| M3j.0 | A unit vector `u` with weights `αᵢ ≥ 0`, `u = −∑ αᵢ zᵢ` and `αᵢ(−⟨u, zᵢ⟩ − margin(u)) = 0` is a max-margin direction |
| M3j.1 | Setting of M3i, with such weights for `ū` and `κ > 0` such that `κ‖v‖ ≤ ∑ αᵢ|⟨v, zᵢ⟩|` for all `v ⊥ ū`: `κγ² ‖w_t − ⟨w_t, ū⟩ū‖ ≤ 2(∑αᵢ)(γ² log n + 3η)` |
| M3j.2 | …and for `t ≥ 1`: `κγ² · log(1 + (ηγ²/4)·t) · ‖w_t/‖w_t‖ − ū‖ ≤ 4(∑αᵢ)(γ² log n + 3η)` |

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
  [`M3b/NonVacuity.lean`](src/ImplicitBias/M3b/NonVacuity.lean) applies the logistic-loss theorems
  to the same data.
  [`M3d/NonVacuity.lean`](src/ImplicitBias/M3d/NonVacuity.lean) does the same for M3c from a nonzero
  starting point and for M3d with `B = 2`.
  [`M3g/NonVacuity.lean`](src/ImplicitBias/M3g/NonVacuity.lean) applies M3g to the loss
  `exp s + log(1 + exp s)`, which is neither of the two losses above.
  [`M3h/NonVacuity.lean`](src/ImplicitBias/M3h/NonVacuity.lean) applies M3h to the loss
  `log(1 + exp(s − 1)) + log(1 + exp s)` from `w₀ = 0`, and proves that the starting condition of M3g
  fails there.
  [`M3j/NonVacuity.lean`](src/ImplicitBias/M3j/NonVacuity.lean) checks the certificate hypotheses of
  M3j on the two-sample data (`ū = (1, 1)/√2`, weights `(1/√2, 1/√2)`, `κ = 1`) and applies M3j
  there.
* Hypotheses avoid division-by-zero junk values (`η * L ≤ 1`, not `η ≤ 1 / L`; `n ≠ 0` for averages).

## Explanations

* [`docs/proof-M1.md`](docs/proof-M1.md): the least-squares argument, following the Lean proof.
* [`docs/proof-M3a.md`](docs/proof-M3a.md): the max-margin argument, following the Lean proof.
* [`docs/proof-M3b.md`](docs/proof-M3b.md): the same for the logistic loss, following the Lean proof.
* [`docs/proof-M3c.md`](docs/proof-M3c.md): loss rates and arbitrary starting points (M3c).
* [`docs/proof-M3d.md`](docs/proof-M3d.md): data of any size, by rescaling (M3d).
* [`docs/proof-M3e.md`](docs/proof-M3e.md): wider step sizes for the logistic loss (M3e).
* [`docs/proof-M3f.md`](docs/proof-M3f.md): the sharp step-size condition for the logistic loss (M3f).
* [`docs/proof-M3g.md`](docs/proof-M3g.md): a class of losses with an exponential tail (M3g).
* [`docs/proof-M3h.md`](docs/proof-M3h.md): any starting point for smooth losses in the class (M3h).
* [`docs/proof-M3i.md`](docs/proof-M3i.md): explicit rates for the margin gap and the direction (M3i).
* [`docs/proof-M3j.md`](docs/proof-M3j.md): the `1/log t` direction rate with a dual certificate (M3j).
* [`docs/explainer.mp4`](docs/explainer.mp4): M1, M3a and M3b animated from real simulations, plus how it was built.

## Scope and novelty

* **M1 is classical** (the Landweber iteration); it is here as groundwork. More general results
  exist in other formal libraries (AutoIP; Tau Ceti has a finite-dimensional Moore–Penrose inverse;
  optlib proves linear rates for strongly convex functions).
* **M3a to M3f are not the full theorem of Soudry et al. (2018):** the exponential loss and the
  logistic loss only (not the general class of exponential-tail losses); a rate for the loss only
  (`O(1/t)`, proved for normalised data started at `0` with `η ≤ 1`), with no rate for the direction
  and no `ŵ log t + ρ(t)` characterisation. For the logistic loss the step-size condition `η L < 8`
  of M3f is, as we read it, the paper's condition `η < 2/(β σ_max(X)²)` rewritten for the averaged
  loss: the smallest valid `L` is `σ_max(X)² / n`. The Lean statements quantify over all valid `L`
  and do not define `σ_max`. For the exponential loss the condition is `η B² R(w₀) ≤ 1`. The loss
  here is the average over samples, where the paper uses the sum. The arguments are in the spirit of
  Soudry et al. and of Ji and Telgarsky (ALT 2021), but were not derived from or compared line by
  line with their papers. The bound `ℓ(y) ≤ ℓ(x) + ℓ'(x)(y − x) + (y − x)²/8` behind M3e and M3f is
  the standard smoothness bound for the logistic function.
* **M3g is not the general class of Soudry et al. either.** Its class of losses is one we chose
  because our argument goes through for it: the tail exponent is fixed to 1, and we do not claim that
  it contains the paper's class. Gradient descent must start where the loss is already small
  (`2cn·R(w₀) ≤ 1`), which excludes the logistic loss started at `0`; for the exponential loss the
  step condition is `η R(w₀) ≤ 3/8`, stronger than M3c. M3g adds losses; it does not replace M3c to M3f.
* **M3h adds nothing for the exponential loss or the logistic loss.** The exponential loss is not
  smooth on the whole line, so M3h does not apply to it. For the logistic loss M3h gives `η < 8` on
  normalised data, which M3e already proves and M3f sharpens. Its new content is losses in the class of
  M3g that are smooth on the whole line and are not the logistic loss, from any starting point; the
  example in the repository is `log(1 + exp(s − 1)) + log(1 + exp s)`, which is still built from the
  same function. The class is the one of M3g, not the class of Soudry et al.
* **M3i is not the direction rate of Soudry et al.** In the setting of M3a (exponential loss from `0`,
  `‖xᵢ‖ ≤ 1`, `0 < η ≤ 1`) it gives `O(1/log t)` for the margin gap of the normalised iterate, which is,
  as we read it, the order of the paper's margin rate. For the direction it bounds the square of the
  distance to `ū` by `O(1/log t)`, so the distance is `O(1/√(log t))`; the paper's Theorem 5 has
  `O(1/log t)` for the distance, which needs the description `w(t) = ŵ log t + ρ(t)` with `ρ` bounded.
  That description is not formalised here. No lower bounds are proved.
* **M3j matches the paper's `O(1/log t)` direction rate, but only under an extra hypothesis.** It is
  the first result here with that rate. The hypothesis is a dual certificate for `ū`: weights `αᵢ ≥ 0`
  on support vectors with `ū = −∑ αᵢ zᵢ`, and a constant `κ > 0` with `κ‖v‖ ≤ ∑ αᵢ|⟨v, zᵢ⟩|` for all
  `v ⊥ ū`. Such weights exist for all separable data (SVM duality), but that is not proved here, and
  `κ > 0` is a real non-degeneracy condition, different from the paper's condition, which holds for
  almost all datasets. M3j.1 bounds only the part of `w_t` orthogonal to `ū`; it is not the paper's
  description `w(t) = ŵ log t + ρ(t)`. Exponential loss from `0` only. No dynamics is used beyond
  M3i: the proof is an argument about any vector whose margin is within a constant of `γ‖w‖`.
* To our knowledge these are the first machine-checked proofs of directional convergence to the
  max-margin solution, based on literature and code searches: Tau Ceti and `openai/math` checked on
  2026-12-08; web search and `facebookresearch/atlas-lean` at commit 618041f checked on 2026-12-09.
  atlas-lean lists the paper's theorem as a roadmap item with no Lean proof attached; its Lean code
  proves that the logistic loss on separable data has infimum zero (not attained), and that SGD from
  zero converges to the minimum-norm interpolant (the least-squares analogue of M1). atlas-lean is an
  automated pipeline that changes daily, so this statement can go out of date at any time.
* **Why machine-checking helps here.** Soudry et al. (2018) has been revised several times since
  publication (arXiv 1710.10345 v5 to v7), including a missing assumption added to Theorem 7, the
  multi-class case, which is not formalised here. A recent study (arXiv 2612.05075) lists the paper
  among published optimization papers in which a language model found errors later corrected by the
  authors. The statements proved here are special cases of the binary results; for them, Lean's kernel
  rules out gaps of this kind.

Related formal work: optlib, the Isabelle AFP entry *First-Order Methods for Smooth Convex
Optimization*, AutoIP, Tau Ceti, atlas-lean (including `MinimumNormInterpolation.lean`, SGD to the
minimum-norm interpolant), lean-rademacher, NTK-Lean.

## Layout

```
src/ImplicitBias/Spec/    frozen statements (no proofs)
src/ImplicitBias/M1/      least-squares proofs
src/ImplicitBias/M3a/     max-margin proofs
src/ImplicitBias/M3b/     max-margin proofs, logistic loss
src/ImplicitBias/M3c/     loss rates; any starting point
src/ImplicitBias/M3d/     data of any size (rescaling); non-vacuity for M3c and M3d
src/ImplicitBias/M3e/     logistic loss with step sizes up to η B² < 8
src/ImplicitBias/M3f/     logistic loss under the sharp condition η L < 8
src/ImplicitBias/M3g/     a class of exponential-tail losses; non-vacuity for M3g
src/ImplicitBias/M3h/     smooth losses in the class from any starting point; non-vacuity for M3h
src/ImplicitBias/M3i/     explicit rates for the margin gap and the direction (exponential loss from 0)
src/ImplicitBias/M3j/     the 1/log t direction rate with a dual certificate; non-vacuity for M3j
src/ImplicitBias/Check.lean, Audit.lean
docs/                     paper proofs, statement review log, explainer video
```

## How it was built

<p align="center"><img src="docs/architecture.png" alt="You review and freeze the statements; Claude drafts or repairs proofs; Lean builds and checks them. Failures return the error log to Claude; passing builds go to you for approval, then to main." width="640"></p>

Maintained by Naveen Raj Govindaraj, who chose the project, reviewed and froze every statement in
`src/ImplicitBias/Spec/` (SHA-256 recorded in `docs/REVIEW.md`) and approved every merge.

The Lean proofs, the paper proofs in `docs/` and most of this README were drafted with an AI assistant
(Claude, by Anthropic). A proof was accepted only when the full `lake build` passed, so correctness rests
on Lean's kernel, not on the assistant or the maintainer. The proofs have not been reviewed line by line
by a human; the statements have.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
