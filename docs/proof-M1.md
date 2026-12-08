# M1: paper proof (matches the Lean proof)

Every statement of `src/ImplicitBias/Spec/M1.lean` (M1.0 to M1.5) has a proof checked by Lean 4 +
Mathlib, in `src/ImplicitBias/M1/`. This is the human-readable version of that proof. Nothing here is
new: gradient descent on least squares is the classical Landweber iteration.

## Setting

* `E`, `F` finite-dimensional real inner product spaces, `X : E → F` linear, `y ∈ F`.
* Objective `f(θ) = ½‖Xθ − y‖²`, gradient `X†(Xθ − y)` with `X†` the adjoint.
* `θ` is a **least-squares (LS) solution** if `X†(Xθ − y) = 0` (the normal equations).
* Gradient descent from `0`: `θ₀ = 0`, `θ_{k+1} = θ_k − η X†(Xθ_k − y)`.

## M1.0: LS solutions are the minimisers

For any `θ` and `h`, `‖X(θ+h) − y‖² = ‖Xθ − y‖² + 2⟨X†(Xθ − y), h⟩ + ‖Xh‖²`.
If the normal equations hold, the middle term vanishes and `θ` is a minimiser. Conversely, at a
minimiser the derivative in every direction `h` is zero, which forces `X†(Xθ − y) = 0`
(`LS.lean`, `isLSSolution_iff_forall_norm_le`).

## M1.3: gradient descent never leaves `(ker X)ᗮ`

Every update is `η X†(·)`, which lies in `range X† = (ker X)ᗮ`. Starting from `0 ∈ (ker X)ᗮ`, induction
keeps every iterate there (`gdLS_mem_orthogonal_ker`). This is the whole source of the bias: gradient
descent cannot move in directions the data cannot see.

## M1.1: exactly one LS solution in `(ker X)ᗮ`

*Existence.* Project `y` orthogonally onto `range X`: `y = a + z` with `a = Xθ` and `z ⊥ range X`.
Then `X†(Xθ − y) = −X†z = 0`, since `⟨X†z, X†z⟩ = ⟨z, X X†z⟩ = 0`. Projecting this `θ` onto
`(ker X)ᗮ` changes `Xθ` by nothing, so it stays an LS solution.

*Uniqueness.* Two LS solutions differ by a vector `d` with `X†Xd = 0`, hence `‖Xd‖² = ⟨X†Xd, d⟩ = 0`,
so `d ∈ ker X`. If both lie in `(ker X)ᗮ`, so does `d`, and `d ∈ ker X ∩ (ker X)ᗮ = {0}`.

## M1.2: it has the smallest norm

Call it `θ*`. Any other LS solution is `θ* + d` with `d ∈ ker X`, `d ≠ 0`, and `d ⊥ θ*`. By Pythagoras
`‖θ* + d‖² = ‖θ*‖² + ‖d‖² > ‖θ*‖²` (`norm_lt_of_isLSSolution`).

## M1.4: the exact rate `(1 − ημ)ᵏ` when `ηL ≤ 1`

Let `e_k = θ_k − θ*`. Since `X†(Xθ* − y) = 0`, the error obeys `e_{k+1} = T e_k` with
`T v = v − η X†Xv`, and every `e_k` is in `(ker X)ᗮ` (M1.3). The key estimate is

    ‖T v‖ ≤ (1 − ημ)‖v‖   for v, T v in (ker X)ᗮ,

proved **without the spectral theorem** (`Rate.lean`). The form `B(u, w) = ⟨Tu, w⟩ = ⟨u, w⟩ − η⟨Xu, Xw⟩`
is symmetric, satisfies `B(u, u) ≥ 0` because `η‖X‖² ≤ ηL ≤ 1`, and `B(u, u) ≤ (1 − ημ)‖u‖²` on
`(ker X)ᗮ` by the lower bound `μ‖u‖² ≤ ‖Xu‖²`. Cauchy–Schwarz for `B` (from the bare fact that a
non-negative quadratic `s²a + 2stb + t²c` has `b² ≤ ac`) gives

    ‖T v‖⁴ = B(v, T v)² ≤ B(v, v) B(T v, T v) ≤ (1 − ημ)² ‖v‖² ‖T v‖².

Iterating from `e₀ = −θ*` gives `‖θ_k − θ*‖ ≤ (1 − ημ)ᵏ ‖θ*‖`.

## M1.5: convergence for every step size with `ηL < 2`

Beyond `ηL ≤ 1` the form `B` may be indefinite, but a cruder estimate suffices (`Convergence.lean`):

    ‖v − η X†Xv‖² = ‖v‖² − 2η‖Xv‖² + η²‖X†Xv‖² ≤ ‖v‖² − η(2 − ηL)‖Xv‖².

On `(ker X)ᗮ` the map `X` is injective, so in finite dimension it is bounded below: some `μ > 0` has
`μ‖v‖² ≤ ‖Xv‖²` (`exists_coercive`). Hence `‖e_{k+1}‖² ≤ (1 − η(2 − ηL)μ)‖e_k‖²` with a factor in
`[0, 1)`, so `e_k → 0` and `θ_k → θ*`. No eigenvalue bound is assumed in the statement.

## Non-vacuity

`M1/NonVacuity.lean`: `X : ℝ² → ℝ` the projection onto the first coordinate, `y = 1`,
`θ* = (1, 0)`, `η = L = μ = 1`. Every hypothesis of M1.4 holds, `ker X` is the second axis, and
`θ* ≠ 0`.
