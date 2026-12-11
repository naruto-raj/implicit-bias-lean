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
M3k proves that the weights of that certificate exist for every separable dataset (duality for the
hard-margin SVM problem) and sum to `1/γ`; the constant `κ > 0` of M3j remains a hypothesis.
M3l gives the description `w_t = ŵ log t + ρ_t` in the same setting: the loss is of exact order `1/t`,
the norm of `w_t` and its component along `ū` are `(log t)/γ` up to an explicit constant for all
separable data, and under the certificate hypothesis of M3j (with its constant `κ > 0`) the remainder
`ρ_t` is bounded, where `ŵ = ū/γ` is the hard-margin SVM solution.
M3m replaces that hypothesis by positivity of the dual weights on the support vectors, which is part of
the paper's own condition as we read it: if some dual certificate is positive on every support vector,
the remainder `ρ_t` is bounded. The bound is shown to exist; it is not explicit.
M3n extends that description beyond the exponential loss started at `0`: for every loss in the class of
M3g (the exponential loss, the logistic loss and their sums), from any starting point, and for every step
size for which the loss tends to zero, the loss is of exact order `1/t`, `‖w_t‖` and `⟨w_t, ū⟩` are
`(log t)/γ` up to a constant, and the remainder `ρ_t` is bounded under the hypothesis of M3m. For the
logistic loss this covers every step with `η L < 8` (the condition of M3f) on data with `‖xᵢ‖ ≤ 1`. The
constants are shown to exist; they are not explicit.
M3o shows that the hypothesis of M3m and M3n holds for almost every dataset (Lebesgue measure on the
signed samples): for almost every separable dataset, every dual certificate is positive on every support
vector, so the remainder `ρ_t` is bounded for the logistic loss (`η L < 8`) and for the exponential loss
(`η R(w₀) ≤ 1`) with no hypothesis on certificates.
M3p covers the datasets that M3o leaves out: on every separable dataset with `‖xᵢ‖ ≤ 1`, for the losses and
step sizes of M3n and with no hypothesis on certificates, the remainder satisfies `‖ρ_t‖ = O(log log t)`.
This is an upper bound only.
M3q is the paper's Theorem 3 for its own loss class, as we read it: every smooth loss whose derivative
has a tight exponential tail with **any** exponents `μ₊, μ₋ > 0` (the logistic loss among them), step
`η β L < 2`, any `w₀`, and data of any size. The loss tends to zero; on every separable dataset
`‖(aγ) w_t − (log t) ū‖ = O(log log t)`; the remainder is bounded when some dual certificate is positive
on every support vector, and so for almost every dataset; and `w_t / ‖w_t‖ → ū`. Here `a` is the
exponent of the tail (`a = 1` for the logistic loss).

A 115-second visual explanation (also in [`docs/explainer.mp4`](docs/explainer.mp4)):

https://github.com/user-attachments/assets/a3d7b3f4-d579-4663-8222-e09feb964d4c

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
| M3k.0 | On separable data the max-margin direction `ū` has weights `αᵢ ≥ 0` with `ū = −∑ αᵢ zᵢ` and `αᵢ(−⟨ū, zᵢ⟩ − γ) = 0` for all `i` |
| M3k.1 | Any such weights (for a unit vector) satisfy `(∑ αᵢ) · γ = 1` |
| M3l.0 | Setting of M3i, for `t ≥ 1`: `γ² ≤ 5t · R(w_t)`; with M3c.0 the loss is of exact order `1/t` |
| M3l.1 | …and `γ² · abs(γ⟨w_t, ū⟩ − log t) ≤ B`, where `B = γ²(log n + log 5 − log(ηγ²)) + 3η` |
| M3l.2 | …and the same for the norm: `γ² · abs(γ‖w_t‖ − log t) ≤ B` |
| M3l.3 | …and with the weights and `κ > 0` of M3j.1: `κγ² · ‖γ w_t − (log t) ū‖ ≤ κB + 2(γ² log n + 3η)`, that is, `w_t = ŵ log t + ρ_t` with `ŵ = ū/γ` and `ρ_t` bounded |
| M3l.4 | On separable data `ŵ = ū/γ` satisfies `−⟨ŵ, zᵢ⟩ ≥ 1` for all `i` and has the smallest norm among all such vectors |
| M3m.0 | If `αᵢ ≥ 0` for all `i` and `αᵢ > 0` on every support vector (sample with `−⟨ū, zᵢ⟩ = γ`), there is `κ > 0` with `κ‖v‖ ≤ ∑ αᵢ · abs⟨v, zᵢ⟩` for all `v` in the span of the support vectors |
| M3m.1 | Setting of M3i, with a dual certificate and such a `κ`: if `w_t − ⟨w_t, ū⟩ū = p + q` with `p` in the span of the support vectors and `q` orthogonal to them, then `κγ² ‖p‖ ≤ 2(∑αᵢ)(γ² log n + 3η)` |
| M3m.2 | Setting of M3i, all separable data: there is `D` with `‖q‖ ≤ D` whenever `w_t = p + q` with `p` in the span of the support vectors and `q` orthogonal to them |
| M3m.3 | Setting of M3i, with a dual certificate that is positive on every support vector: there is `D` with `‖γ w_t − (log t) ū‖ ≤ D` for all `t ≥ 1` |
| M3n.0 | `exp(−u)` and `exp(−u)/(1 + exp(−u))` (minus the derivatives of the exponential and logistic losses, in the paper's variable `u`) have a tight exponential tail in the sense of Definition 2 of Soudry et al., as we read it, with all six constants equal to `1` |
| M3n.1 | Any loss in the class `IsTailLoss`, `‖xᵢ‖ ≤ 1`, any `w₀`, any `η > 0`, if the loss tends to `0` along gradient descent: there are `c₁ > 0` and `c₂` with `c₁ ≤ t · R(w_t) ≤ c₂` for `t ≥ 1` |
| M3n.2 | …and there is `D` with `abs(γ⟨w_t, ū⟩ − log t) ≤ D` and `abs(γ‖w_t‖ − log t) ≤ D` for `t ≥ 1` |
| M3n.3 | …and with a dual certificate that is positive on every support vector: there is `D` with `‖γ w_t − (log t) ū‖ ≤ D` for all `t ≥ 1` |
| M3n.4 | Logistic loss, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · L < 8` with `L` as in M3f.0, and such a certificate: the conclusion of M3n.3 |
| M3n.5 | Any loss in the class that is smooth on the whole line as in M3h.0, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · β < 2`, and such a certificate: the conclusion of M3n.3 |
| M3n.6 | Exponential loss, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · R(w₀) ≤ 1`, and such a certificate: the conclusion of M3n.3 |
| M3o.0 | For almost every dataset of `n` samples (Lebesgue measure on the space of signed samples): if it is separable, every dual certificate of `ū` is positive on every support vector |
| M3o.1 | For almost every dataset: if `‖xᵢ‖ ≤ 1` and the data are separable, then for the logistic loss, any `w₀` and any step with `η · L < 8` (`L` as in M3f.0), there is `D` with `‖γ w_t − (log t) ū‖ ≤ D` for all `t ≥ 1` |
| M3o.2 | For almost every dataset: the same for the exponential loss, any `w₀` and any step with `η · R(w₀) ≤ 1` |
| M3p.0 | Any loss in the class `IsTailLoss`, `‖xᵢ‖ ≤ 1`, separable data, any `w₀`, any `η > 0`, if the loss tends to `0` along gradient descent: there is `D` with `‖γ w_t − (log t) ū‖ ≤ D (1 + log log t)` for all `t ≥ 3`; no hypothesis on dual certificates |
| M3p.1 | Logistic loss, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · L < 8` with `L` as in M3f.0: the conclusion of M3p.0 |
| M3p.2 | Any loss in the class that is smooth on the whole line as in M3h.0, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · β < 2`: the conclusion of M3p.0 |
| M3p.3 | Exponential loss, `‖xᵢ‖ ≤ 1`, any `w₀`, `η · R(w₀) ≤ 1`: the conclusion of M3p.0 |
| M3q.0 | The logistic loss is in the class `IsSmoothTailLoss` (our reading of the paper's Assumptions 2 and 3: smooth, derivative with a tight exponential tail with any exponents `μ₊, μ₋ > 0`), with `β = 1/4` and all six tail constants `1` |
| M3q.1 | Any loss in the class `IsSmoothTailLoss`, separable data of any size, `L` as in M3f.0, any `w₀`, any step with `η · β · L < 2`: the loss tends to `0` along gradient descent |
| M3q.2 | …and there is `D` with `‖(aγ) w_t − (log t) ū‖ ≤ D (1 + log log t)` for all `t ≥ 3`, where `a` is the exponent of the tail; no hypothesis on dual certificates |
| M3q.3 | …and with a dual certificate that is positive on every support vector: there is `D` with `‖(aγ) w_t − (log t) ū‖ ≤ D` for all `t ≥ 1` |
| M3q.4 | For almost every dataset (as in M3o.0): if it is separable, then for every loss in the class, every valid `L`, any `w₀` and any step with `η · β · L < 2`, the conclusion of M3q.3 with no hypothesis on certificates |
| M3q.5 | Under the hypotheses of M3q.1: `w_t ≠ 0` from some step on, and `w_t / ‖w_t‖ → ū` |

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
  [`M3k/NonVacuity.lean`](src/ImplicitBias/M3k/NonVacuity.lean) checks M3k and its corollary on the
  same data and weights.
  [`M3l/NonVacuity.lean`](src/ImplicitBias/M3l/NonVacuity.lean) and
  [`M3l/Example.lean`](src/ImplicitBias/M3l/Example.lean) check the hypotheses of M3l on the same data
  (`κ = 1`, `η = 1`) and apply its five statements there.
  [`M3m/NonVacuity.lean`](src/ImplicitBias/M3m/NonVacuity.lean) checks the hypotheses of M3m.3 on other
  data (`(−1/2, 0)` and `(−4/5, 3/5)`, one support vector) and proves that the `κ` hypothesis of M3l.3
  fails there; [`M3m/Example.lean`](src/ImplicitBias/M3m/Example.lean) applies M3m to them.
  [`M3n/NonVacuity.lean`](src/ImplicitBias/M3n/NonVacuity.lean) checks the hypotheses of M3n.4 on the same
  data for the logistic loss, with a nonzero starting point and `η = 2`, and shows that the loss tends to
  zero there; M3l and M3m (exponential loss from `0`, `η ≤ 1`) do not cover that case.
  [`M3o/NonVacuity.lean`](src/ImplicitBias/M3o/NonVacuity.lean) proves that the separable datasets with
  `‖xᵢ‖ ≤ 1` have positive Lebesgue measure when the space is not `0`, so the hypotheses inside "for almost
  every dataset" in M3o.1 and M3o.2 hold on a set that is not null.
  [`M3p/NonVacuity.lean`](src/ImplicitBias/M3p/NonVacuity.lean) checks the hypotheses of M3p.3 on the data
  `(−1/2, 0)` and `(−1/2, 1/2)` (two support vectors) and proves that no dual certificate is positive on both,
  so the hypothesis of M3m.3 and M3n.3 fails there.
  [`M3q/NonVacuity.lean`](src/ImplicitBias/M3q/NonVacuity.lean) proves that the loss
  `log(1 + eˢ) + (2/3) log(1 + e^{3s/2})` is in `IsSmoothTailLoss` with tail exponents `μ₊ = μ₋ = 1/2`
  and is not in `IsTailLoss` for any constants, so M3n and M3p say nothing about it, and checks the
  hypotheses of M3q.2 for it on the two-sample data with `L = 1` and `η = 1`.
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
* [`docs/proof-M3k.md`](docs/proof-M3k.md): existence of the dual certificate, and a corollary for M3j (M3k).
* [`docs/proof-M3l.md`](docs/proof-M3l.md): `w_t = ŵ log t + ρ_t` with a bounded remainder (M3l).
* [`docs/proof-M3m.md`](docs/proof-M3m.md): bounded remainder under positive dual weights (M3m).
* [`docs/proof-M3n.md`](docs/proof-M3n.md): the same description for a class of losses, any start, more step sizes (M3n).
* [`docs/proof-M3o.md`](docs/proof-M3o.md): the hypothesis of M3m and M3n holds for almost every dataset (M3o).
* [`docs/proof-M3p.md`](docs/proof-M3p.md): the remainder is `O(log log t)` on every separable dataset (M3p).
* [`docs/proof-M3q.md`](docs/proof-M3q.md): the paper's loss class, step sizes and unnormalised data (M3q).
* [`docs/explainer.mp4`](docs/explainer.mp4): M1, M3a, M3b and the remainder of Part 4 animated from real simulations, the 79 checked statements, and how it was built.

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
  That description is the subject of M3l (non-degenerate case only). No lower bounds on these rates are proved.
* **M3j matches the paper's `O(1/log t)` direction rate, but only under an extra hypothesis.** It is
  the first result here with that rate. The hypothesis is a dual certificate for `ū`: weights `αᵢ ≥ 0`
  on support vectors with `ū = −∑ αᵢ zᵢ`, and a constant `κ > 0` with `κ‖v‖ ≤ ∑ αᵢ|⟨v, zᵢ⟩|` for all
  `v ⊥ ū`. Such weights exist for all separable data (SVM duality, proved in M3k), but
  `κ > 0` is a real non-degeneracy condition, different from the paper's condition, which holds for
  almost all datasets. M3j.1 bounds only the part of `w_t` orthogonal to `ū`; it is not the paper's
  description `w(t) = ŵ log t + ρ(t)`. Exponential loss from `0` only. No dynamics is used beyond
  M3i: the proof is an argument about any vector whose margin is within a constant of `γ‖w‖`.
* **M3k is SVM duality in the form M3j needs, and nothing more.** On separable data it gives weights
  `αᵢ ≥ 0` with `ū = −∑ αᵢ zᵢ` and `αᵢ(−⟨ū, zᵢ⟩ − γ) = 0`, and shows `(∑ αᵢ)γ = 1`. Existence only: no
  uniqueness, and no claim that every support vector gets a positive weight. A corollary in
  `M3k/Corollary.lean` (a consequence of M3j.2 and M3k, not a frozen statement) rewrites M3j.2 as
  `κγ³ · log(1 + (ηγ²/4)·t) · ‖w_t/‖w_t‖ − ū‖ ≤ 4(γ² log n + 3η)` for the weights that M3k provides. The
  constant `κ > 0` is still a hypothesis and can fail to exist. M3k itself says nothing about gradient
  descent.
* **M3l is the paper's description `w(t) = ŵ log t + ρ(t)` with `ρ` bounded, but only under a condition
  stronger than the paper's.** Setting of M3a (exponential loss from `0`, `‖xᵢ‖ ≤ 1`, `0 < η ≤ 1`). For
  all separable data the loss is between `γ²/(5t)` and `4/(ηγ²t)`, and `‖w_t‖` and `⟨w_t, ū⟩` are
  `(log t)/γ` up to an explicit constant (M3l.0 to M3l.2). The bounded remainder (M3l.3) needs the
  certificate hypothesis of M3j with its constant `κ > 0`: `κ‖v‖ ≤ ∑ αᵢ|⟨v, zᵢ⟩|` for **every** `v`
  orthogonal to `ū` in the whole space. This forces the support vectors with positive weight, together
  with `ū`, to span the whole space, so data lying in a proper subspace fail the condition even when
  nothing is degenerate inside that subspace. M3m removes this restriction. As we read Soudry et al.,
  in general they prove `‖ρ(t)‖ = O(log log t)`; that bound is M3p.
  Nothing is proved about the limit of `ρ(t)`. The loss here is the average
  over samples, which changes only constants. The constants are explicit and not optimised.
* **M3m is the paper's bounded remainder, as we read it, under positivity of the dual weights, with a
  bound that is not explicit.** Hypothesis: some dual certificate is positive on every support vector (the
  `α_n ≠ 0` part of the paper's Lemma 12; no spanning condition, no linear independence, no uniqueness
  of the dual variables). Conclusion (M3m.3): there is `D` with `‖γ w_t − (log t) ū‖ ≤ D` for all `t ≥ 1`.
  `D` is only shown to exist: the proof sums a convergent series (`∑ t^{−(1+ε)}`), and the statement
  gives no formula for it. Apart from M3m to M3q, every constant in this repository is explicit. Our reading of the paper
  (Theorems 3 and 4, Lemma 12) was made through an automated reading of the arXiv PDF, not line by line.
  That almost all datasets satisfy the hypothesis is M3o. The case where every certificate vanishes on some
  support vector is M3p (`O(log log t)`). Not proved: the limit of `ρ(t)`. Exponential loss from `0`
  only. The example in `M3m/NonVacuity.lean` satisfies the hypothesis of M3m.3 and provably fails the
  `κ` hypothesis of M3l.3.
* **M3n extends M3l and M3m to more losses, starting points and step sizes; it is still not the loss class
  of Soudry et al.** Losses: the class `IsTailLoss` of M3g, which contains the exponential loss, the logistic
  loss and their sums. In effect its tail exponents are `μ₊ = μ₋ = 1`; the paper's Assumption 3 allows any
  `μ₊, μ₋ > 0`, and exponents below `1` are not covered. The paper's Definition 2 (tight exponential tail)
  is written in Lean and shown to hold for the exponential and logistic losses (M3n.0), but no theorem here
  takes it as a hypothesis. Step sizes: M3n.1 to M3n.3 assume that the loss tends to zero along gradient
  descent; M3n.4 to M3n.6 supply that from M3f (logistic loss, `η L < 8`, which as we read it is the paper's
  range for the logistic loss, here on data with `‖xᵢ‖ ≤ 1`), from M3h (`η β < 2`, narrower than the paper
  for other smooth losses) and from M3c (exponential loss, `η R(w₀) ≤ 1`). M3n covers the exponential loss,
  which, as we read it, the paper's Assumption 2 (a `β`-Lipschitz derivative) does not. Data are normalised
  (`‖xᵢ‖ ≤ 1`), which the paper does not assume. The hypothesis for the bounded remainder is that of M3m.3
  and can fail. None of the constants `c₁`, `c₂`, `D` is explicit: the proofs restart the iteration at a step
  where the loss is small, and that step is not explicit. Definition 2 was checked against the PDF via an
  automated reading (not line by line). Not proved here: the limit of `ρ(t)`. General tail exponents are
  M3q. The `O(log log t)` case is M3p. That almost all datasets satisfy the hypothesis is M3o.
* **M3o is the "almost all datasets" part of the paper's Theorem 3, as we read it, for the losses and step
  sizes of M3n.4 and M3n.6.** "Almost every" means: outside a set of Lebesgue measure zero in the space of
  datasets of `n` signed samples `zᵢ = −yᵢ xᵢ` in a finite-dimensional space. The translation to "almost
  every `x`, for every labelling" (flipping signs preserves Lebesgue measure) is not formalised. M3o.0
  proves only that dual weights are positive on support vectors; the other properties in the paper's
  Lemma 12 (at most `d` support vectors, linear independence, unique dual variables) are not proved and
  are not needed here. M3o says nothing about the datasets in the exceptional set (M3p does: `O(log log t)`
  on every separable dataset); that set is not described, only shown to be null. The bound `D` is still not
  explicit, the data are still normalised in M3o.1 and M3o.2, and the loss class is still that of M3n. The
  proof is not the paper's: the exceptional datasets are covered by finitely many closed sets whose
  slices in one sample lie in a hyperplane, and Fubini's theorem concludes.
* **M3p is the `O(log log t)` bound of the paper's Theorem 3, as we read it, for the losses and step sizes of
  M3n; it is not the paper's Theorem 13.** On every separable dataset with `‖xᵢ‖ ≤ 1`, with no hypothesis on
  dual certificates, there is `D` with `‖γ w_t − (log t) ū‖ ≤ D (1 + log log t)` for all `t ≥ 3`. As we read
  it, the paper derives this from an expansion `w(t) = ∑ₘ ŵ_m log^{∘m}(t) + ρ(t)` with `ρ` bounded, over a
  nested sequence of max-margin problems (Theorem 13, Appendix C). That expansion is not stated and not
  proved here. The proof is not the paper's: it uses a dual certificate, one auxiliary direction for the
  support vectors where the certificate vanishes, and one potential function. It is an upper bound only:
  nothing is proved about sharpness, that is, we do not show that the remainder is unbounded on any dataset.
  The loss class (`IsTailLoss`, tail exponents `1` in effect), the normalisation and the step sizes are
  those of M3n, with the same differences from the paper; `D` is not explicit. The example in
  `M3p/NonVacuity.lean` satisfies the hypotheses of M3p.3 and provably fails the hypothesis of M3n.3. Our
  reading of Theorem 13 was made through an automated reading of the arXiv PDF, not line by line.
* **M3q is the paper's Theorem 3, as we read it, for the paper's own loss class and step sizes.** Losses: the
  class `IsSmoothTailLoss`, our reading of Assumptions 2 and 3: `φ > 0`, `φ' > 0`, `φ → 0` in the tail,
  smoothness `φ(s + δ) ≤ φ(s) + φ'(s) δ + (β/2) δ²` (implied by a `β`-Lipschitz derivative, and the only form
  used), `φ'` bounded below on every half-line `[S, ∞)` (our reading of `lim sup ℓ' < 0`), and a tight
  exponential tail of `−ℓ'` with any constants `c, a, μ₊, μ₋ > 0` (Definition 2). The constant `a` is not
  normalised to `1`, so the statements have `(aγ) w_t`. Step sizes: `η β L < 2` with `L` as in M3f, which as
  we read it is the paper's `η < 2 β⁻¹ σ_max⁻²` for the average loss. Data: any size, no normalisation.
  Conclusions: the loss tends to zero (M3q.1), `O(log log t)` remainder on every separable dataset (M3q.2),
  bounded remainder under positive dual weights (M3q.3) and for almost every dataset (M3q.4), and convergence
  in direction (M3q.5). Differences from the paper: the loss is the average over samples (the paper uses the
  sum), which changes only constants; the exponential loss is not in the class (it is not smooth on the
  whole line; as we read it, it is not in the paper's class either, and M3n.6, M3o.2 and M3p.3 cover it); the
  constants `D` are not explicit. Not proved: the limit of the remainder (Theorem 4), sharpness of
  `log log t`, the nested expansion (Theorem 13), the multi-class case. The proof follows the paper's
  potential argument (a shift `w̃` on the span of the positive-weight samples, then a recursion for the
  remainder), with the direction of M3p added for M3q.2. The example in `M3q/NonVacuity.lean` has tail
  exponents `1/2`, below what M3n and M3p allow. The class is our reading of Assumptions 2 and 3, made
  through an automated reading of the arXiv PDF, not line by line.
* To our knowledge these are the first machine-checked proofs of directional convergence to the
  max-margin solution, based on literature and code searches: Tau Ceti and `openai/math` checked on
  2026-12-08; web search and `facebookresearch/atlas-lean` at commit 618041f checked on 2026-12-09; web
  search for formalizations of Soudry et al. in Lean, Coq and Isabelle repeated on 2026-12-10, none found.
  atlas-lean lists the paper's theorem as a roadmap item with no Lean proof attached; its Lean code
  proves that the logistic loss on separable data has infimum zero (not attained), and that a limit of
  SGD from zero that interpolates the data has minimum norm (convergence is assumed there, not proved;
  the least-squares analogue of M1). atlas-lean is an
  automated pipeline that changes daily, so this statement can go out of date at any time.
* **Why machine-checking helps here.** Soudry et al. (2018) has been revised several times since
  publication (arXiv 1710.10345 v5 to v7), including a missing assumption added to Theorem 7, the
  multi-class case, which is not formalised here. A recent study (arXiv 2612.05075) lists the paper
  among published optimization papers in which a language model found errors later corrected by the
  authors. M3q covers the binary Theorem 3 as we read it, with the differences listed under M3q; for the
  statements proved here, Lean's kernel rules out gaps of this kind.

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
src/ImplicitBias/M3k/     existence of the dual certificate (SVM duality); corollary and non-vacuity for M3k
src/ImplicitBias/M3l/     w_t = ŵ log t + ρ_t with a bounded remainder; non-vacuity and example for M3l
src/ImplicitBias/M3m/     bounded remainder under positive dual weights; non-vacuity and example for M3m
src/ImplicitBias/M3n/     the same description for a class of losses, any start, more step sizes; non-vacuity for M3n
src/ImplicitBias/M3o/     the hypothesis of M3m and M3n holds for almost every dataset; non-vacuity for M3o
src/ImplicitBias/M3p/     the remainder is O(log log t) on every separable dataset; non-vacuity for M3p
src/ImplicitBias/M3q/     the paper's loss class, step sizes and unnormalised data; non-vacuity for M3q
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
