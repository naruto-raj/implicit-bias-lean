# M3n: paper plan (DRAFT, for review before any proof work)

Statements: `src/ImplicitBias/Spec/M3n.lean` (draft). This note says what is claimed, how it
relates to Soudry et al. (2018), and how each statement will be proved. Nothing here is
proved in Lean yet.

The paper was read through an automated reading of arXiv 1710.10345 (Assumptions 2 and 3,
Definition 2, Theorems 3 and 4), not line by line. Every sentence below about the paper is
"as we read it" and should be checked by the owner against the PDF.

## 1. What the paper assumes, and what M3n assumes

| | Paper (Theorem 3) | M3n |
|---|---|---|
| Loss | Assumption 2 (positive, differentiable, decreasing to 0, `β`-smooth, derivative bounded away from 0 on the wrong side) and Assumption 3 (minus the derivative has a tight exponential tail, Definition 2, any `μ₊, μ₋ > 0`) | `IsTailLoss` of M3g: `φ' > 0`, `a·exp(min s 0) ≤ φ`, `abs(φ − φ') ≤ c·φ·φ'`, smoothness relative to `φ'` for steps of size at most 1 |
| Logistic loss | covered | covered (M3g.3) |
| Exponential loss | not globally smooth; I could not confirm from the automated reading how the paper treats it | covered (M3g.2) |
| Tail exponents | any `μ₊, μ₋ > 0` | in effect `μ₊ = μ₋ = 1` only |
| Step size | `η < 2 β⁻¹ σ_max⁻²(X)`, sum of losses | every `η > 0` for which the loss tends to zero; see section 2 |
| Starting point | any | any |
| Data | separable | separable, `norm (z i) ≤ 1` |
| Conclusion | `w(t) = ŵ log t + ρ(t)`, `ρ` bounded for almost all datasets, `O(log log t)` in general | `ρ` bounded when some dual certificate is positive on every support vector (the condition of M3m.3); nothing in the other case |

Where our reading differs from the paper, or falls short of it:

1. **The class is not the paper's.** `IsTailLoss` asks `abs(φ − φ') ≤ c·φ·φ'` on the whole
   line. For a loss with `φ'(s) = exp(s)(1 + exp(μ s))` and `μ < 1` this fails in the tail
   (the left side is of order `exp((1+μ)s)`, the right side of order `exp(2s)`), although
   the paper covers it. Our potential argument (M3g) uses the condition in exactly this
   form. Covering `μ < 1` needs a different potential (with `R^μ` in place of `R`) and a
   way to pass from Definition 2 to an inequality between `φ` and `φ'`, which involves
   integrating the tail. I have not planned that; it would be a separate milestone, and I
   would rather the owner decide whether it is wanted.
2. **Definition 2 is stated but used only in M3n.0.** `HasTightExpTail` is there so that a
   reader can see the paper's definition in Lean and see that `exp` and the logistic loss
   satisfy it. No theorem of M3n takes it as a hypothesis.
3. **Normalisation.** We assume `norm (z i) ≤ 1`; the paper does not. Rescaling the data
   rescales `η`; this is not formalised.
4. **Average instead of sum.** Gradient descent on the average with step `η` is gradient
   descent on the sum with step `η / n`.

## 2. Step sizes covered, precisely

M3n.1 to M3n.3 hold for any `η > 0` and any `w₀` **provided the loss tends to zero** along
the iteration. That hypothesis is discharged by earlier milestones:

| Statement | Loss | Step sizes | From |
|---|---|---|---|
| M3n.4 | logistic | `η·L < 8`, any `L` with `(1/n) ∑ ⟪v, z i⟫² ≤ L·norm(v)²` for all `v` | M3f.0 |
| M3n.5 | in the class and `β`-smooth on the line | `η·β < 2` | M3h.0 |
| M3n.6 | exponential | `η·R(w₀) ≤ 1` | M3c.3 |

For the logistic loss: with the sum of losses and step `η_s = η / n`, the paper's condition
`η_s < 2 β⁻¹ σ_max⁻²` with `β = 1/4` reads `η σ_max² / n < 8`, which is `η·L < 8` for the
smallest valid `L`. So M3n.4 covers the paper's whole range of step sizes for the logistic
loss, on data with `norm (z i) ≤ 1`. For other smooth losses M3n.5 is narrower than the
paper (it uses `1` in place of `σ_max² / n`). For the exponential loss the range is the
one of M3c; I make no comparison with the paper there.

Not covered: larger steps (nothing is claimed when the loss does not tend to zero), and the
condition `η B² R(w₀) ≤ 1` of M3d for data with `norm (z i) ≤ B` (M3n assumes `B = 1`).

## 3. Proofs

Notation: `R_t = genLoss φ z (w t)`, `Q_t` the average of `φ'`, `γ = margin z u₀`.

**Step 0 (restart).** Since `R_t → 0`, pick `T` with `2 c n R_T ≤ 1`, `2 η R_T ≤ 1`,
`8 K η R_T ≤ 3` and `n R_T < a` (as in the proof of M3h.1). By `gdGenFrom_add`, the
iteration from step `T` on is gradient descent from `w_T`, and all lemmas of M3g apply to
it: the loss does not increase, `Q ≤ 2R`, `2R ≤ 3Q`, `norm (grad) ≤ Q`.

**Step 1 (upper rate).** M3g has `R_{t+1} ≤ R_t − (η γ²/9) R_t²`, hence
`(1 + (η γ²/9) R_T k) R_{T+k} ≤ R_T`, so `t R_t` is bounded for `t ≥ T`.

**Step 2 (lower rate, new).** No convexity is assumed, so the argument of M3l.0 is replaced
by the smoothness condition of the class read backwards. With `s' = s + δ`,
`φ(s) ≤ φ(s') − φ'(s') δ + K φ'(s') δ²` when `abs δ ≤ 1`. Along one step,
`abs δ ≤ η·norm(grad) ≤ 2 η R ≤ 1`, so after averaging
`R ≤ R' + (1 + K)(2 η R) Q' ≤ R'(1 + 4 (1 + K) η R)`, that is
`1/R' ≤ 1/R + 4 (1 + K) η`. By induction `R_{T+k} (1/R_T + 4 (1 + K) η k) ≥ 1`, so `t R_t`
is bounded below by a positive constant for `t ≥ T`.

**Step 3 (finitely many early steps).** A sequence bounded for `t ≥ T` is bounded (induction
on `T`); for the lower bound use `R_t > 0`. This gives **M3n.1** for all `t ≥ 1`.

**Step 4 (M3n.2).** Lower side: `margin z w ≤ γ ⟪w, u₀⟫` (M3l) and
`log a − log (n R) ≤ margin z w` once `n R < a` (M3g), with Step 1:
`γ ⟪w_t, u₀⟫ ≥ log t − const`. Upper side: the potential of M3g,
`γ² log R_t + γ³ norm(w_t) + A R_t`, does not increase from step `T` on, so
`γ norm(w_t) ≤ −log R_t + const`, and Step 2 gives `−log R_t ≤ log t + const`. Since
`⟪w, u₀⟫ ≤ norm w`, both quantities are within a constant of `log t` for `t ≥ T`; Step 3
extends to `t ≥ 1`. The same two facts give the margin gap
`γ norm(w_t) − margin z (w_t) ≤ const`.

**Step 5 (the loss against `exp` in the tail, new).** There are `s₀` and `b` with
`φ' s ≤ b·exp s` for `s ≤ s₀`. Proof without integrals, by two monotone functions on
`s ≤ s₀`, where `s₀` is such that `c φ(s₀) ≤ 1/2` (so `φ ≤ 2φ'` and `φ' ≤ 2φ` there):
(i) `φ(s) exp(−s/2)` is nondecreasing, so `φ(s) ≤ φ(s₀) exp((s − s₀)/2)`;
(ii) `log φ(s) − s + 4 c φ(s₀) exp((s − s₀)/2)` is nondecreasing, because its derivative is
`φ'/φ − 1 + 2 c φ(s₀) exp((s − s₀)/2) ≥ −2 c φ(s) + 2 c φ(s₀) exp((s − s₀)/2) ≥ 0` by (i).
Hence `φ(s) ≤ b' exp s`, and `φ' ≤ 2φ`. Mathlib: `monotoneOn_of_deriv_nonneg` on `Set.Iic`.
If (ii) turns out awkward in Lean, (i) alone suffices for Step 7 with a weaker exponent;
I will say so in the proof note if I use that route.

**Step 6 (the part in the span of the support vectors).** `sum_abs_orth_le` (M3m) and M3m.0
are stated for an arbitrary vector `w` with a margin-gap bound, so with Step 4 they give a
bound on the component of `w_t − ⟪w_t, u₀⟫ u₀` in the span of the support vectors, for
`t ≥ T`, exactly as in M3m.1.

**Step 7 (the part orthogonal to the support vectors).** As in M3m.2. For a sample that is
not a support vector, `exponent_bound` (M3m, pure arithmetic) with Step 4 gives
`⟪w_t, z i⟫ ≤ −(1 + ε) log t + const`, so by Step 5 `φ'(⟪w_t, z i⟫) ≤ K' t^(−(1+ε))` for
large `t`. The component of the gradient orthogonal to the support vectors only involves
such samples, the series `∑ t^(−(1+ε))` converges, so that component of `w_t` is bounded.

**Step 8 (M3n.3).** Combine Steps 4, 6, 7 as in M3m.3
(`norm_smul_sub_smul_le` of M3l is stated for an arbitrary `w`), then Step 3.

**M3n.4, M3n.5, M3n.6.** M3n.3 with the class membership M3g.3, the hypothesis, M3g.2, the
consistency statement M3g.5 (`gdGenFrom` is `gdLogisticFrom`, resp. `gdExpFrom`), and the
convergence of the loss from M3f.0, M3h.0, M3c.3.

**M3n.0.** For `u > 1`: `exp(−u) ≤ (1 + exp(−u)) exp(−u)` and
`(1 − exp(−u)) exp(−u) ≤ exp(−u)`; for the logistic loss, with `x = exp(−u) > 0`,
`x/(1 + x) ≤ x ≤ (1 + x) x` and `(1 − x) x ≤ x/(1 + x)` because `(1 − x)(1 + x) ≤ 1`.

## 4. What is reused, what is new

Reused: M3g (descent, potential, margin from the loss), M3h (restart), M3j/M3m static
lemmas, M3m `exponent_bound`, `exists_gap`, `norm_orth_sq_le`, `inner_le_of_gap`, M3l
`margin_le_mul_inner`, `norm_smul_sub_smul_le`.
New: Step 2 (lower rate without convexity), Step 3, Step 5, and the versions of M3m's
dynamic lemmas for `gradGenLoss` and for `t ≥ T`.

## 5. Checks before freezing

* Numerical check (not a proof): logistic loss on three points in the plane, with
  `(η, w₀)` = `(1, 0)`, `(7.5, (3,−5))`, `(20, (−2,4))` (`η L` = 0.54, 4.08, 10.87; the last
  is outside M3n.4): `norm (γ w_t − log t · u₀)` and `t R_t` stay bounded up to `t = 10⁶`.
* Non-vacuity example after freezing: logistic loss on the dataset of the M3m example, with
  a nonzero `w₀` and a step `η > 1`, so that no earlier milestone covers it.

## 6. Questions for the owner

1. Is it acceptable that M3n proves the description for `IsTailLoss` (logistic and `exp`
   included) and only *states* the paper's Definition 2, with the gap for `μ < 1` written
   in the Spec file and README? The alternative is a further milestone for general `μ`.
2. Constants are not explicit (`∃ D`), as in M3m. Explicit constants are possible for the
   logistic loss from `0` with `η ≤ 1` (M3b has explicit bounds) if wanted, as an addition.
3. Please check Definition 2 against the PDF: the six constants, their positivity, the
   strict inequalities `u > u₊`, `u > u₋`, and that Assumption 3 is about minus the
   derivative.
