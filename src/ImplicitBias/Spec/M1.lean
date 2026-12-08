/-
# M1 specification: gradient descent on least squares (frozen statements)

Definitions and statements only. Each statement is a `Prop`-valued definition (`M1_0` … `M1_5`);
this file contains no proofs and no `sorry`. Proofs live in `ImplicitBias/M1/`, and
`ImplicitBias/Check.lean` ties each finished proof to its statement here. So this file
changes only when a definition or a statement changes, which is exactly when a new human
review is needed (AutoIP-style: the risk lies in the statements, not the proofs).

Setting: `E`, `F` finite-dimensional real inner product spaces,
`X : E →L[ℝ] F`, `y : F`. Objective `f θ = ½‖X θ - y‖²`,
gradient `X† (X θ - y)` where `X†` is the adjoint.

Design choices (to avoid junk-value traps):
* step-size conditions are written `η * L ≤ 1` / `η * L < 2`, never `η ≤ 1 / L`
  (in Lean `1 / 0 = 0`, which would silently make hypotheses vacuous);
* `0 < L` and `0 < μ` are explicit hypotheses;
* the limit `θs` is characterised directly (row space + normal equations),
  with no pseudoinverse; the bridge to a Moore–Penrose inverse is a separate file.

Positioning: this is a classical fact (Landweber iteration). Closely related and
more general results exist in AutoIP (arXiv 2611.06962); Tau Ceti has a finite-
dimensional Moore–Penrose inverse; optlib has linear rates for strongly convex
functions. We claim no novelty for M1; it is infrastructure for M2–M3.
-/
import ImplicitBias.Imports

open Filter Topology

namespace ImplicitBias

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Gradient descent on `½‖X θ - y‖²` with constant step `η`, started at `θ₀`. -/
noncomputable def gdLS (X : E →L[ℝ] F) (y : F) (η : ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 =>
      gdLS X y η θ₀ k - η • (ContinuousLinearMap.adjoint X) (X (gdLS X y η θ₀ k) - y)

/-- `θ` satisfies the normal equations `X† (X θ - y) = 0`,
i.e. `θ` minimises `‖X θ - y‖`. -/
def IsLSSolution (X : E →L[ℝ] F) (y : F) (θ : E) : Prop :=
  (ContinuousLinearMap.adjoint X) (X θ - y) = 0

/-- **M1.0** Normal-equation solutions are exactly the minimisers of `‖X θ - y‖`. -/
def M1_0 (X : E →L[ℝ] F) (y : F) (θ : E) : Prop :=
  IsLSSolution X y θ ↔ ∀ θ' : E, ‖X θ - y‖ ≤ ‖X θ' - y‖

/-- **M1.1** There is exactly one least-squares solution orthogonal to `ker X`. -/
def M1_1 (X : E →L[ℝ] F) (y : F) : Prop :=
  ∃! θ : E, θ ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ ∧ IsLSSolution X y θ

/-- **M1.2 (minimum norm)** That solution has strictly the smallest norm
among all least-squares solutions. -/
def M1_2 (X : E →L[ℝ] F) (y : F) : Prop :=
  ∀ θs θ : E, θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ → IsLSSolution X y θs →
    IsLSSolution X y θ → θ ≠ θs → ‖θs‖ < ‖θ‖

/-- **M1.3 (row-space invariance)** From `0`, every iterate lies in `(ker X)ᗮ`. -/
def M1_3 (X : E →L[ℝ] F) (y : F) : Prop :=
  ∀ (η : ℝ) (k : ℕ), gdLS X y η 0 k ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ

/-- **M1.4 (exact linear rate)** With `‖X‖² ≤ L`, `η L ≤ 1`, and `μ` a lower bound
for `‖X v‖² / ‖v‖²` on `(ker X)ᗮ`, the error contracts by `(1 - η μ)` per step. -/
def M1_4 (X : E →L[ℝ] F) (y : F) : Prop :=
  ∀ η L μ : ℝ, 0 < L → ‖X‖ ^ 2 ≤ L → 0 < μ →
    (∀ v ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ, μ * ‖v‖ ^ 2 ≤ ‖X v‖ ^ 2) →
    0 < η → η * L ≤ 1 →
    ∀ θs : E, θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ → IsLSSolution X y θs →
    ∀ k : ℕ, ‖gdLS X y η 0 k - θs‖ ≤ (1 - η * μ) ^ k * ‖θs‖

/-- **M1.5 (implicit bias, full step-size range)** For any `0 < η` with `η L < 2`,
gradient descent from `0` converges to the minimum-norm least-squares solution.
No lower eigenvalue bound is assumed (finite dimension supplies one). -/
def M1_5 (X : E →L[ℝ] F) (y : F) : Prop :=
  ∀ η L : ℝ, 0 < L → ‖X‖ ^ 2 ≤ L → 0 < η → η * L < 2 →
    ∀ θs : E, θs ∈ (LinearMap.ker (X : E →ₗ[ℝ] F))ᗮ → IsLSSolution X y θs →
    Tendsto (gdLS X y η 0) atTop (𝓝 θs)

end ImplicitBias
