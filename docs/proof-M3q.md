# M3q: paper plan (DRAFT, for review before any proof work)

Statements: `src/ImplicitBias/Spec/M3q.lean` (draft). Nothing here is proved in Lean yet.

The owner's instruction for this milestone: general tail exponents `μ₊, μ₋ > 0` (the paper's
full Assumption 3) and the paper's step range `η < 2 β⁻¹ σ_max⁻²`; M3n stays unchanged.

Statements about the paper are "as we read it", from an automated reading of arXiv
1710.10345 (Assumptions 1 to 3, Definition 2, Theorem 3, Appendix A); not line by line.

## 0. What is matched and what is not (please read first)

1. **Loss class.** `IsSmoothTailLoss` is our reading of Assumptions 2 and 3, with two
   conditions written in the form the proof uses: the quadratic upper bound instead of a
   `β`-Lipschitz derivative (weaker hypothesis), and "`φ'` bounded below on every half-line
   `[S, ∞)`" instead of `lim sup ℓ' < 0` (a consequence of the paper's condition). Please
   check these two against the PDF; I could not compare the wording line by line.
2. **Tail constants.** `a` and `c` are kept general (the paper normalises `a = c = 1`), so
   the statements read `(a γ) • w t`.
3. **Step size.** `η β L < 2` with `L` as in M3f; for the average loss this is the paper's
   range as we read it. No normalisation `‖z i‖ ≤ 1` anywhere in M3q.
4. **Claims of Theorem 3 covered:** direction (M3q.5), `ŵ log t + ρ(t)` with
   `‖ρ‖ = O(log log t)` for all separable data (M3q.2), `ρ` bounded for almost all datasets
   (M3q.4). Not covered, as before: the limit of `ρ` (Theorem 4), Theorem 13, sharpness.
5. **The exponential loss is outside the class** (not smooth). It stays covered by M3n to
   M3p only.
6. **Size.** This is a new development, not a corollary: M3n's proofs use the condition
   `|φ - φ'| ≤ c φ φ'` of `IsTailLoss`, which fails for exponents below 1. I estimate 1200
   to 1800 lines of Lean in about eight proposals. The plan below is one potential-function
   argument (as in M3p and, as we read it, as in the paper's Appendix A), which replaces the
   chain rates → growth → decay of M3n. Reused as is: M3k.0, `exists_cert_dir`,
   `kappa_posSpan`, `sq_step_bound`, the series lemmas of M3p, M3o.0, M3h.2, M3n.0.

## 1. M3q.0 and M3q.1

**M3q.0.** Derivative: M3b. Smoothness: M3h.2. Tail: M3n.0. `log (1 + exp s) → 0` at `-∞`.
`φ' s = exp s / (1 + exp s)` is increasing, so `φ' s ≥ φ' S` for `s ≥ S`.

**M3q.1.** With `G = ∇R(w)`: by `smooth` and the definition of `L`,
`R(w - η G) ≤ R(w) - η (1 - η β L / 2) ‖G‖²`. Hence `R(w t)` decreases and
`∑ ‖G(w t)‖² ≤ R(w₀) / (η (1 - η β L / 2)) < ∞` (D1). So `G(w t) → 0`. For a unit `u` with
`⟪u, z i⟫ ≤ -γ' < 0`: `γ' (1/n) ∑ φ'(s_i) ≤ -⟪u, G⟫ ≤ ‖G‖`, so `φ'(s_i(t)) → 0` for each `i`.
By `deriv_lower`, `s_i(t) → -∞`; by `tendsto_zero`, `φ(s_i(t)) → 0`; so `R → 0`.
Consequence (D2): for every `S` there is `T` with `s_i(t) ≤ S` for all `i`, `t ≥ T`.

## 2. The potential (M3q.2 and M3q.3)

Fix a certificate `α ≥ 0` of `u₀`, put `S₁ = {i : α i > 0}`, `W = span {z i : i ∈ S₁}`, and
let `v ⊥ W` with `⟪v, z i⟫ ≤ -1` on the support vectors with `α i = 0` (from
`exists_cert_dir` for M3q.2; `v = 0` and the given `α` for M3q.3).

**Step A (a shift `w̃`).** There is `w̃ ∈ W` with

    ∑_{i ∈ S₁} (η c / n) exp (a ⟪w̃, z i⟫) • z i = -(a γ)⁻¹ • u₀.                    (A)

Proof: on `W` minimise `F x = ∑_{i∈S₁} ((η c / (n a)) exp (a ⟪x, z i⟫) - α i ⟪x, z i⟫ / (a γ))`.
Each summand, as a function of `y = ⟪x, z i⟫`, is convex and at least `m + k |y|` with
`k > 0`; with `kappa_posSpan`, `F x ≥ M + k' ‖x‖` on `W`, so a minimiser exists on a closed
ball of `W` (compactness). At the minimiser the derivative of `τ ↦ F (x + τ d)` vanishes for
every `d ∈ W`; the gradient of `F` lies in `W`; so it is `0`, which is (A) since
`u₀ = -∑ α i • z i`. (The paper needs the same object; as we read it, it is obtained there
for almost all datasets from linear independence. (A) needs no independence.)

**Step B (the recurrence).** For `t ≥ 3` let `ℓ_t = log (log t)` and

    r_t = w t - (log t / (a γ)) • u₀ - w̃ - (2 ℓ_t / a) • v,      x_i = ⟪r_t, z i⟫.

Then `a s_i = a ⟪w t, z i⟫ = (log t / γ) ⟪u₀, z i⟫ + a ⟪w̃, z i⟫ + 2 ℓ_t ⟪v, z i⟫ + a x_i`.
For `t ≥ T` (D2) all `s_i` are in the tail, where
`c (1 - e^{μ₋ s}) e^{a s} ≤ φ'(s) ≤ c (1 + e^{μ₊ s}) e^{a s}`. In
`‖r_{t+1}‖² = ‖r_t‖² + 2 ⟪Δ, r_t⟫ + ‖Δ‖²` the terms of `⟪Δ, r_t⟫` are:

* `i ∈ S₁` (`⟪u₀, z i⟫ = -γ`, `⟪v, z i⟫ = 0`), together with the `u₀` term and (A):
  `(κ_i / t) x_i (1 - e^{a x_i} (1 + ε_i))` with `κ_i = (η c / n) e^{a ⟪w̃, z i⟫}` and
  `-e^{μ₋ s_i} ≤ ε_i ≤ e^{μ₊ s_i}`. If `x_i` and `1 - e^{a x_i}(1 + ε_i)` have opposite signs
  the term is `≤ 0`. Otherwise `|a x_i| ≤ 2 |ε_i|` and `|1 - e^{a x_i}(1+ε_i)| ≤ |ε_i|`, and
  then `|ε_i| ≤ C t^{-μ}` with `μ = min μ₊ μ₋` (because `x_i` is small), so the term is at
  most `C t^{-1-2μ}`: summable.
* support vectors with `α i = 0`: as in M3p Step 4, at most `C / (t (log t)²)`.
* `i` not a support vector (`-⟪u₀, z i⟫ ≥ γ + δ`): if `x_i ≥ 0` the term is `≤ 0`; else it is
  at most `C t^{-(1+δ/γ)} (log t)^K`, summable (`log t ≤ t^ε / ε`).
* replacing `log (1 + 1/t)` by `1/t`, and the `v` term: at most
  `(C / t² + (2/a) ‖v‖ (ℓ_{t+1} - ℓ_t)) ‖r_t‖`.

`‖Δ‖² ≤ 3 η² ‖G(w t)‖² + C / t²`, with summable partial sums by (D1). So
`‖r_{t+1}‖² ≤ ‖r_t‖² + a_t + b_t ‖r_t‖` and `sq_step_bound` gives
`‖r_t‖ ≤ C + (4/a) ‖v‖ ℓ_t`.

**Step C.** `(a γ) • w t - log t • u₀ = (a γ) • (r_t + w̃ + (2 ℓ_t / a) • v)`. This is M3q.2
(with early steps absorbed as in M3p). With `v = 0` it is M3q.3 for `t ≥ T`, and
`exists_bound_of_eventually` gives all `t ≥ 1`.

## 3. M3q.4 and M3q.5

**M3q.4.** By M3o.0, for almost every `z`: if `z` is separable, every certificate is positive
on every support vector; one exists (M3k.0); apply M3q.3.

**M3q.5.** From M3q.2, with `λ_t = log t / (a γ) → ∞`: `‖w t - λ_t • u₀‖ ≤ C (1 + ℓ_t)` and
`(1 + ℓ_t) / λ_t → 0`. So `‖w t‖ ≥ λ_t - C (1 + ℓ_t) > 0` eventually, and
`‖w t / ‖w t‖ - u₀‖ ≤ 2 ‖w t - λ_t • u₀‖ / λ_t → 0`.

## 4. Checks so far

* Numerical (not a proof): a loss with `μ₊ = 0.3`, `φ' s = e^s (1 + e^{0.3 s}) / (1 + e^{1.3 s})`,
  `η = 3`, `w₀ = (0.3, -0.2)`, up to `t = 10⁶`. On the data of `M3m/NonVacuity.lean` (one
  support vector) `‖γ w_t - log t u₀‖` increases by 0.085, 0.044, 0.022 over the last three
  decades of `t` (consistent with a bounded remainder approached like `t^{-0.3}`). On the data
  of `M3p/NonVacuity.lean` (degenerate) the same quantity divided by `1 + log log t` stays
  below `0.72`.
* The case analysis for `i ∈ S₁` in Step B is the place where exponents below 1 matter; it
  was checked by hand for both signs of `x_i`.
* Not checked beyond the sketch: the constants `K` and `ε` in the non-support term, and the
  exact Mathlib lemmas for Step A (minimiser on a compact set, derivative zero at a minimum).
  If Step A turns out longer than expected I will say so before spending on it.

## 5. Proposed order of proposals after the freeze

1. M3q.0; 2. descent and M3q.1 with (D1), (D2); 3. Step A; 4. real-variable lemmas for
Step B (the three kinds of terms); 5. Step B recurrence; 6. M3q.2 and M3q.3; 7. M3q.4 and
M3q.5; 8. non-vacuity (a loss with `μ₊ < 1` in the class, on the two example datasets);
9. README/REVIEW status. Each proof file starts with `set_option maxHeartbeats 100000`.
