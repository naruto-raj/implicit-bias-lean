# M3p: paper plan (DRAFT, for review before any proof work)

Statements: `src/ImplicitBias/Spec/M3p.lean` (draft). Nothing here is proved in Lean yet.

The owner's instruction for this milestone: the degenerate case, `‖ρ(t)‖ = O(log log t)`;
the paper's nested sequence of max-margin problems; draft and plan first; flag anything that
cannot be matched exactly.

Statements about the paper are "as we read it", from an automated reading of arXiv
1710.10345 (Theorem 3, Theorem 13 and Appendix C); not line by line.

## 0. What is matched and what is not (please read first)

1. **Matched in form:** Theorem 3's claim that the remainder is `O(log log t)` on every
   separable dataset. M3p.0 states `‖γ • w t - log t • u₀‖ ≤ D (1 + log (log t))` for
   `t ≥ 3`, with no hypothesis on dual certificates.
2. **Not matched: Theorem 13.** The paper gets the bound from an expansion
   `w(t) = ∑ₘ ŵ_m log^{∘m}(t) + ρ(t)`, `ρ` bounded, where `ŵ_1, …, ŵ_M` solve a nested
   sequence of max-margin problems. M3p does not state this expansion. Reason: for the
   upper bound `O(log log t)` only the first step of the nesting is needed (section 2), and
   that proof is short. The full expansion needs an induction over the levels and, at each
   level, the analogue of M3n for a time-changed iteration; I have no plan for it that I
   would call reliable. If you want Theorem 13 itself, it should be a separate milestone
   after M3q, and I would first write a plan for two levels (`M = 2`) only.
3. **Not matched: the paper's proof.** The proof below is a different argument (one
   auxiliary direction and one potential function).
4. **Not matched: loss class and step sizes.** As in M3n: the class `IsTailLoss` (tail
   exponents 1 in effect), `‖z i‖ ≤ 1`, and the step sizes of M3n.4 to M3n.6. M3q is where
   the general exponents are planned.
5. **Not stated: sharpness.** Nothing says the remainder is ever unbounded. (A numerical
   run on a degenerate dataset, section 4, agrees with growth of order `log log t`, but
   that is not a proof and is not claimed.)

## 1. Statements

* **M3p.0** `IsTailLoss`, `‖z i‖ ≤ 1`, separable, any `w₀`, `η > 0`, loss tends to zero
  along gradient descent, `u₀` the max-margin direction, `γ` its margin. Then there is `D`
  with `‖γ • w t - log t • u₀‖ ≤ D (1 + log (log t))` for all `t ≥ 3`.
* **M3p.1 to M3p.3** the same under the step sizes of M3n.4 (logistic), M3n.5 (smooth),
  M3n.6 (exponential).

## 2. Proof of M3p.0

Notation: `s_i(t) = ⟪w t, z i⟫`; the gradient step is
`w (t+1) = w t - (η/n) ∑ φ'(s_i) • z i` with `φ' > 0`.

**Facts already proved (M3k, M3m, M3n), valid for `t ≥ T`:**

* (F1) `exists_growth`: `log t - D ≤ margin z (w t)` and `γ ‖w t‖ ≤ log t + D`; hence
  `|γ ⟪w t, u₀⟫ - log t| ≤ D` and `s_i ≤ -log t + D` for every `i`;
* (F2) `sum_abs_orth_le`: for every certificate `α`,
  `∑ α i |⟪w t - ⟪w t, u₀⟫ u₀, z i⟫| ≤ C`;
* (F3) `exists_decay_gen`: `φ'(s_i) ≤ K_d t^{-(1+ε)}` for every `i` that is not a support
  vector;
* (F4) `exists_deriv_le_mul_exp`: `φ'(s) ≤ B exp s` for `s` below a fixed tail point;
  with (F1), `φ'(s_i) ≤ B e^D / t` for every `i`.

**Step 1 (a certificate with the largest support).** There is a certificate `α` such that
every certificate `α'` vanishes wherever `α` does. Proof: certificates form a convex set
(the three conditions are linear in `α`, plus `α ≥ 0`), and one exists (M3k.0). For each
`i` choose a certificate that is positive at `i` if there is one, any certificate
otherwise; take the average of these `n` certificates.

Let `S₁ = {i : α i > 0}` and `W = span {z i : i ∈ S₁}`. Then `u₀ ∈ W`. Let `Z` be the set
of support vectors `i` with `α i = 0` (the degenerate ones). If `Z = ∅` this is the
situation of M3n.3.

**Step 2 (a direction for the degenerate support vectors).** There is `v` orthogonal to `W`
with `⟪v, z i⟫ ≤ -1` for every `i ∈ Z`. (This is the feasibility of the paper's second
max-margin problem; we need any feasible point, not the minimiser.)
Proof: if `Z = ∅` take `v = 0`. Otherwise let `Q` be the orthogonal projection onto `W⊥`
and apply `exists_min_norm_comb` (M3k) to the family `Q z i`, `i ∈ Z` (padded to `Fin n` by
repeating one member): `p = -∑ l i • Q z i` with `l` in the simplex and
`‖p‖² ≤ -⟪p, Q z i⟫`. If `p ≠ 0`, `v = p / ‖p‖²` works (`p ∈ W⊥`, so
`⟪p, Q z i⟫ = ⟪p, z i⟫`). If `p = 0`, then `∑_{i∈Z} l i • z i ∈ W`, say
`= ∑_{j∈S₁} c j • z j`. For small `ε > 0`, `α' = α + ε (l - c)` is nonnegative, represents
`u₀`, and is supported on support vectors, so it is a certificate; it is positive at some
`i ∈ Z` where `α` vanishes. This contradicts Step 1.

**Step 3 (the part in `W` is bounded).** Write `w t = P_t + q_t`, `P_t ∈ W`, `q_t ∈ W⊥`.
As in M3m.0 (same proof, for `W` in place of the span of all support vectors) there is
`κ > 0` with `κ ‖x‖ ≤ ∑ α i |⟪x, z i⟫|` for `x ∈ W`. By (F2), and since `⟪q_t, z i⟫ = 0`
when `α i > 0`: `‖P_t - ⟪w t, u₀⟫ u₀‖ ≤ D_p` for `t ≥ T`.

Consequence, for `i ∈ Z` (a support vector, so `⟪u₀, z i⟫ = -γ`):
`s_i = -γ ⟪w t, u₀⟫ + ⟪P_t - ⟪w t, u₀⟫ u₀, z i⟫ + ⟪q_t, z i⟫ ≤ -log t + D + D_p + ⟪q_t, z i⟫`,
so by (F4)

    φ'(s_i) ≤ (B₁ / t) exp ⟪q_t, z i⟫     for i ∈ Z, t ≥ T.            (1)

**Step 4 (the part in `W⊥`: a potential function).** `q_{t+1} = q_t - (η/n) ∑ φ'(s_i) Q z i`,
and `Q z i = 0` for `i ∈ S₁`. Let `ℓ_t = log (log t)` (`t ≥ 3`), `δ_t = ℓ_{t+1} - ℓ_t ≥ 0`,
and

    r_t = q_t - 2 ℓ_t • v.

Then `‖r_{t+1}‖² = ‖r_t‖² + 2 ⟪Δ_t, r_t⟫ + ‖Δ_t‖²` with
`Δ_t = -(η/n) ∑ φ'(s_i) Q z i - 2 δ_t • v`. The terms of `⟪Δ_t, r_t⟫`:

* `i ∈ S₁`: zero.
* `i` not a support vector: at most `(η/n) K_d t^{-(1+ε)} ‖r_t‖` by (F3).
* `i ∈ Z`: the term is `(η/n) φ'(s_i) y` with `y = -⟪z i, r_t⟫`. If `y ≤ 0` it is `≤ 0`.
  If `y > 0`: `⟪q_t, z i⟫ = -y + 2 ℓ_t ⟪v, z i⟫ ≤ -y - 2 ℓ_t`, so by (1) the term is at most
  `(η B₁ / (n t)) · y e^{-y} · e^{-2 ℓ_t} ≤ η B₁ / (n t (log t)²)`.
  This is where the factor `2` (any number above 1) is used: `∑ 1 / (t (log t)²)` converges.
* the last term: at most `2 δ_t ‖v‖ ‖r_t‖`.

Also `‖Δ_t‖ ≤ C / t` by (F4) and `δ_t ≤ 1 / t`. Altogether, for `t ≥ T`,

    ‖r_{t+1}‖² ≤ ‖r_t‖² + a_t + b_t ‖r_t‖,
    a_t = 2 η B₁ / (t (log t)²) + C² / t²,   b_t = 2 η K_d t^{-(1+ε)} + 4 ‖v‖ δ_t.

**Step 5 (a discrete comparison lemma).** If `x_t ≥ 0`, `a_t, b_t ≥ 0` and
`x_{t+1}² ≤ x_t² + a_t + b_t x_t` for `t ≥ T`, then
`x_t ≤ 1 + x_T + ∑_{T ≤ j < t} (a_j + b_j)`. Proof: induction; with `y_t` the right-hand
side, `y_t ≥ 1` gives `x_{t+1}² ≤ y_t² + (a_t + b_t) y_t ≤ y_{t+1}²`.

Sums: `∑ a_j < ∞`; `∑_{j<t} b_j ≤ const + 4 ‖v‖ (ℓ_t - ℓ_T)` (telescoping). For
`∑ 1/(j (log j)²)` I plan the elementary telescoping bound
`1/(j (log j)²) ≤ 1/log (j-1) - 1/log j` (from `log (j/(j-1)) ≥ 1/j`), to avoid depending
on a Mathlib series lemma I have not found.

So `‖r_t‖ ≤ C' + 4 ‖v‖ ℓ_t` and `‖q_t‖ ≤ ‖r_t‖ + 2 ℓ_t ‖v‖ ≤ C' + 6 ‖v‖ ℓ_t`.

**Step 6 (assemble).** `γ • w t - log t • u₀ = (γ ⟪w t, u₀⟫ - log t) • u₀
+ γ • (P_t - ⟪w t, u₀⟫ u₀) + γ • q_t`, with norms `≤ D`, `≤ γ D_p`, `≤ γ (C' + 6 ‖v‖ ℓ_t)`
for `t ≥ max T 3`. The finitely many steps `3 ≤ t < T` are absorbed in `D` because
`1 + log (log t) ≥ 1` there (`exists_bound_of_eventually`).

## 3. M3p.1 to M3p.3

As M3n.4 to M3n.6: the loss tends to zero by M3f (logistic), M3h (smooth), M3c
(exponential); then M3p.0. For the exponential and the logistic loss the iterations are
identified with `gdGenFrom` as in `M3n/Corollaries.lean`.

## 4. Checks so far

* Numerical (not a proof): exponential loss, `η = 1`, `w₀ = 0`,
  `z = ((-1/2, 0), (-1/2, 1/2), (-0.9, -0.2))`. Here `u₀ = (1, 0)`, `γ = 1/2`, the only
  certificate is supported on the first sample, and the second sample is a support vector
  with weight zero. Up to `t = 3·10⁶`, `‖ρ t‖ / (1 + log log t)` stays below `0.89` and
  flattens, and for `t ≥ 10³` `t · log t · exp(s₂)` stays between 16 and 18, which is what Step 4
  predicts for the degenerate sample.
* Each step above uses only lemmas already in the repository or elementary real analysis.
  New Lean work: Steps 1, 2 (convexity of certificates, the perturbation argument), the
  generalisation of M3m.0 to `W`, Step 4 (the longest), Step 5.

## 5. Proposed order of proposals after the freeze

1. non-vacuity example (the dataset of section 4, in `EuclideanSpace ℝ (Fin 2)`: the
   hypotheses of M3p.0 hold and the hypothesis of M3n.3 fails);
2. Steps 1 and 2; 3. Step 3; 4. Step 5 and the series bound; 5. Step 4; 6. M3p.0;
7. M3p.1 to M3p.3; 8. README/REVIEW status.

Per note #34, each new proof file starts with `set_option maxHeartbeats 100000`.
