# M3m: bounded remainder under positive dual weights

Status: **statements reviewed and frozen (2026-12-09). M3m.0 to M3m.3 proved.**
Statements: [`src/ImplicitBias/Spec/M3m.lean`](../src/ImplicitBias/Spec/M3m.lean). The Lean
proofs follow the plan below; see "Lean proof" at the end.

Setting and notation of `proof-M3l.md`: exponential loss `R(w) = (1/n) ∑ exp⟨w, z_i⟩`,
gradient descent `w_t` from `0`, `‖z_i‖ ≤ 1`, separable data, `0 < η ≤ 1`, max-margin
direction `ū`, `γ = margin(ū)`, `a_t = ⟨w_t, ū⟩`, `C = γ² log n + 3η`, and `B` as in M3l.
A dual certificate is a vector of weights `α_i ≥ 0` with `ū = −∑ α_i z_i` and
`α_i(−⟨ū, z_i⟩ − γ) = 0`; it exists by M3k.0, and `(∑ α_i)γ = 1` by M3k.1.

`S = {i : −⟨ū, z_i⟩ = γ}` is the set of support vectors, `span S` the span of
`{z_i : i ∈ S}`. Note `ū ∈ span S`, because `α_i = 0` off `S`.

## Which condition of the paper is matched

Source: Soudry, Hoffer, Shpigel Nacson, Gunasekar, Srebro, arXiv 1710.10345v7. **How it was
read:** through an automated summary of the arXiv PDF (the first 100 000 of about 123 000
characters), not line by line. At review (2026-12-09) the owner checked the three points
below against the PDF via an automated reading of Theorems 3, 4 and Lemma 12 (not line by
line), and they matched.

As we read it:

1. Theorem 3 (with Theorem 9 in Appendix A): for every separable dataset
   `w(t) = ŵ log t + ρ(t)` with `‖ρ(t)‖ = O(log log t)`, and for almost all datasets `ρ(t)`
   is bounded.
2. Lemma 12 (Appendix B) is where "almost all" comes from: for almost all datasets the dual
   variables are unique, there are at most `d` support vectors, and `α_n ≠ 0` for every
   support vector.
3. Theorem 4 has one more condition, `rank(X_S) = rank(X)` (the support vectors span the
   data), and concludes that `ρ(t)` converges.

**What M3m assumes:** only that some dual certificate is positive on every support vector
(the `α_n ≠ 0` part of point 2).

**Where our reading or our route differs:**

* M3m does not assume that the support vectors are linearly independent, nor that there are
  at most `d` of them, nor that the dual variables are unique. As we read the paper, its
  proof uses a vector `w̃` with `η exp(−x_nᵀ w̃) = α_n` on `S`, which needs more than
  positivity; the plan below does not use `w̃`.
* The owner's note asked for a `κ`-type bound "on the span of the data". That is what one
  gets when the support vectors span the data (the extra condition of Theorem 4). It is not
  needed for boundedness. M3m proves the `κ` bound on the span of the **support vectors**
  (M3m.0, M3m.1) and treats the rest of the space by a separate argument that uses the
  dynamics (M3m.2). So M3m.3 covers datasets whose support vectors do not span the data.
* M3m.2 and M3m.3 give a bound `D` that exists, not a formula. Every earlier constant in the
  repository is explicit.

## What is claimed

| | Statement |
|---|---|
| M3m.0 | If `α_i ≥ 0` and `α_i > 0` on `S`, there is `κ > 0` with `κ‖v‖ ≤ ∑ α_i · abs⟨v, z_i⟩` for all `v ∈ span S` |
| M3m.1 | With a certificate and such a `κ`: if `w_t − a_t ū = p + q`, `p ∈ span S`, `q ⊥ S`, then `κγ² ‖p‖ ≤ 2(∑α_i) C` |
| M3m.2 | For all separable data there is `D` with `‖q‖ ≤ D` whenever `w_t = p + q`, `p ∈ span S`, `q ⊥ S` |
| M3m.3 | If a certificate is positive on `S`, there is `D` with `‖γ w_t − (log t) ū‖ ≤ D` for all `t ≥ 1` |

M3m.3 is M3l.3 with the hypothesis "`κ > 0` on everything orthogonal to `ū`" replaced by
"positive weight on every support vector". The two hypotheses are not comparable in general
(a certificate can satisfy the `κ` condition and still vanish on a redundant support vector),
so neither statement replaces the other; M3l stays as it is.

## What is not claimed

* Nothing about the limit of `ρ(t)`.
* Nothing about how many datasets satisfy the hypothesis ("almost all" is M3o).
* Not the case where every certificate vanishes on some support vector (M3p).
* Exponential loss from `0`, `‖z_i‖ ≤ 1`, `0 < η ≤ 1` only (other losses are M3n).

## Plan of proof

**M3m.0 (compactness).** `f(v) = ∑ α_i |⟨v, z_i⟩|` is continuous. The set
`K = {v ∈ span S : ‖v‖ = 1}` is compact (finite dimension; `span S` is closed). If `K` is
empty, `span S = {0}` and any `κ` works. Otherwise `f` attains its minimum `κ` on `K`. If
`κ = 0` at `v₀`, then `⟨v₀, z_i⟩ = 0` for all `i ∈ S` (as `α_i > 0` there), so `v₀` is
orthogonal to `span S` and lies in it: `v₀ = 0`, contradicting `‖v₀‖ = 1`. So `κ > 0`, and
`f(v) ≥ κ‖v‖` on `span S` by homogeneity.

**M3m.1 (static, as M3j.1).** Let `o = w_t − a_t ū = p + q`.

* `⟨q, ū⟩ = −∑ α_i ⟨q, z_i⟩ = 0`, since `α_i = 0` off `S` and `q ⊥ S`. So `⟨p, ū⟩ = 0`.
* For every `i`: `α_i ⟨p, z_i⟩ = α_i ⟨o, z_i⟩` (both sides vanish off `S`; on `S`,
  `⟨q, z_i⟩ = 0`). Hence `∑ α_i |⟨p, z_i⟩| = ∑ α_i |⟨o, z_i⟩|`.
* The proof of M3j.1 bounds the right side: `γ² ∑ α_i |⟨o, z_i⟩| ≤ 2(∑ α_i) C` (this is the
  step before `κ` is used there; it needs only the certificate and M3i.0).
* `κ‖p‖ ≤ ∑ α_i |⟨p, z_i⟩|` by hypothesis.

**M3m.2 (dynamic).** Let `w_T = p + q` with `p ∈ span S`, `q ⊥ S`.

1. `‖q‖² = ⟨w_T, q⟩ = −η ∑_{t<T} ⟨∇R(w_t), q⟩ = −η ∑_{t<T} (1/n) ∑_{i∉S} exp⟨w_t, z_i⟩ ⟨z_i, q⟩`,
   because the support vectors are orthogonal to `q`. So `‖q‖ ≤ η ∑_{t<T} E_t` with
   `E_t = (1/n) ∑_{i∉S} exp⟨w_t, z_i⟩`.
2. There is `δ > 0` with `−⟨ū, z_i⟩ ≥ γ + δ` for all `i ∉ S` (finitely many samples). With
   `o_t = w_t − a_t ū` and `a_t ≥ 0`: `⟨w_t, z_i⟩ ≤ −(γ + δ) a_t + ‖o_t‖` for `i ∉ S`.
3. `‖o_t‖² = ‖w_t‖² − a_t² ≤ 2‖w_t‖(‖w_t‖ − a_t)` and
   `γ(‖w_t‖ − a_t) ≤ γ‖w_t‖ − margin(w_t) ≤ C/γ²` (Step 4 of M3l and M3i.0). So
   `‖o_t‖² ≤ 2C‖w_t‖/γ³`: the orthogonal part grows at most like `√(log t)`.
4. By M3l.1 and M3l.2, for `t ≥ 1`: `γ a_t ≥ log t − B/γ²` and `γ‖w_t‖ ≤ log t + B/γ²`.
5. So for `t ≥ 1` and `i ∉ S`, with `L = log t` and constants `b, c` depending on the data:
   `⟨w_t, z_i⟩ ≤ −(1 + δ/γ) L + b + √(c (L + b))`. Using `√(c x) ≤ ε x + c/(4ε)` with
   `ε = δ/(2γ)`: `⟨w_t, z_i⟩ ≤ −(1 + ε) L + K`, i.e. `E_t ≤ e^K · t^{−(1+ε)}`.
6. `∑_{t≥1} t^{−(1+ε)}` converges, so `∑_{t<T} E_t ≤ E_0 + e^K ∑_{t≥1} t^{−(1+ε)} =: D/η`.

**M3m.3.** Take `κ` from M3m.0. Let `P` be the orthogonal projection of `w_t` on `span S`
and `q = w_t − P`, so `q ⊥ S`. Then `w_t − a_t ū = (P − a_t ū) + q` with
`P − a_t ū ∈ span S`. M3m.1 bounds `‖P − a_t ū‖`, M3m.2 bounds `‖q‖`, and M3l.1 bounds
`|γ a_t − log t|`. Finally
`‖γ w_t − (log t) ū‖ ≤ γ‖P − a_t ū‖ + γ‖q‖ + |γ a_t − log t|`.

## Numerical check of the statements (not a proof)

Two datasets whose support vectors do not span the data, so that M3l.3 does not apply
(its `κ` condition fails): `{(−0.5, 0), (−0.8, 0.6)}` in the plane (one support vector) and
three samples in space with two support vectors. Gradient descent with `η = 1` for `10⁶`
steps: `‖γ w_t − (log t) ū‖` settles at about `2.23` and `2.17`, and the coordinate
orthogonal to the support vectors converges.

## Where Mathlib lacks pieces

For M3m as drafted nothing is missing, as far as we can tell without having built it:
compactness of the unit sphere and closedness of subspaces in finite dimension, the
orthogonal projection onto a subspace, and summability of `∑ 1/n^p` for `p > 1`
(`Real.summable_nat_rpow_inv`) are all in Mathlib. The work is in Step 5 and 6 of M3m.2
(real-analysis bookkeeping with `Real.rpow`), which is the longest proof so far.

## Example for non-vacuity

The plane dataset above scaled as `z_0 = (−1/2, 0)`, `z_1 = (−4/5, 3/5)`: `ū = (1, 0)`,
`γ = 1/2`, one support vector, certificate `α = (2, 0)`. It satisfies the hypothesis of
M3m.3 and fails the `κ` hypothesis of M3l.3 (take `v = (0, 1)`).

In Lean: [`src/ImplicitBias/M3m/NonVacuity.lean`](../src/ImplicitBias/M3m/NonVacuity.lean)
(hypotheses, and `strong_kappa_fails`: the `κ` hypothesis fails for every choice of weights
satisfying the slackness condition) and
[`src/ImplicitBias/M3m/Example.lean`](../src/ImplicitBias/M3m/Example.lean) (M3m.0, M3m.2
and M3m.3 applied).

## Lean proof

* [`src/ImplicitBias/M3m/Static.lean`](../src/ImplicitBias/M3m/Static.lean): `m3m_0`
  (compactness) and `m3m_1`.
* [`src/ImplicitBias/M3m/Exponent.lean`](../src/ImplicitBias/M3m/Exponent.lean): Steps 2 to
  5 of M3m.2, ending in `exists_decay`: `exp⟨w_t, z_i⟩ ≤ K (t^(1+ε))⁻¹` off the support.
* [`src/ImplicitBias/M3m/Dynamic.lean`](../src/ImplicitBias/M3m/Dynamic.lean): Steps 1 and
  6, `m3m_2`. The bound is `D = 1 + η K ∑_{t≥1} t^{-(1+ε)}`, with `ε = δ/(2γ)` and `K` from
  `exists_decay`; `δ` is the gap between the margin and the nearest sample that is not a
  support vector. It is not an explicit formula in the data.
* [`src/ImplicitBias/M3m/Main.lean`](../src/ImplicitBias/M3m/Main.lean): `m3m_3`, using the
  orthogonal decomposition with respect to the span of the support vectors.

Two small deviations from the plan, neither affecting a statement: the sum over `t` starts
from `w_1` (with `‖w_1‖ ≤ 1` handled separately) rather than from `w_0`, and the inequality
`√(c x) ≤ ε x + c/(4ε)` is used in squared form, so no square root appears in Lean.
