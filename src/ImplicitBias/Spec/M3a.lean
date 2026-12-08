/-
# M3a specification: max-margin implicit bias for the exponential loss (frozen; see docs/REVIEW.md)

Definitions and statements only. Each statement is a `Prop`-valued definition
(`M3a_0` … `M3a_3`); this file contains no proofs and no `sorry`. Proofs live in
`ImplicitBias/M3a/`, and `ImplicitBias/Check.lean` ties each finished proof to its
statement here. Paper proof: `docs/proof-M3a.md`. This file must be human-reviewed and
recorded in `docs/REVIEW.md` before it counts as frozen.

Data convention: for samples `x i` with labels `y i ∈ {1, -1}` put `z i = -(y i) • x i`.
Then `‖z i‖ = ‖x i‖`, the sample `i` is classified correctly by `w` iff `⟪w, z i⟫ < 0`,
and the exponential loss is `(1/n) ∑ exp ⟪w, z i⟫`. Everything is stated in terms of `z`.

Design choices (to avoid junk-value traps):
* `n ≠ 0` is a hypothesis (`NeZero n`), so `(n : ℝ)⁻¹` is a genuine average;
* the max-margin direction `u₀` is characterised directly (unit norm, maximal margin on the
  unit ball); no supremum `γ` and no SVM duality appear in the statements;
* the direction `(‖w t‖)⁻¹ • w t` is only meaningful when `w t ≠ 0`; that is a separate
  conclusion of the main theorem.
* every statement carries `[FiniteDimensional ℝ V]` explicitly: a `Prop` definition only
  picks up a `variable` instance that its body uses, so leaving it to `variable` would
  silently state M3a.1–M3a.3 for all inner product spaces.

Scope: exponential loss, `w 0 = 0`, constant step `0 < η ≤ 1`, `‖z i‖ ≤ 1`, all separable
data, no rate. This is not the full theorem of Soudry et al. (2018).
-/
import ImplicitBias.Imports

open Filter Topology
open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- Margin of `w` on signed data `z`: the smallest value of `-⟪w, z i⟫`. -/
noncomputable def margin (z : Fin n → V) (w : V) : ℝ :=
  Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
    fun i => -⟪w, z i⟫

/-- The data is linearly separable: some `u` has `⟪u, z i⟫ < 0` for every `i`. -/
def Separable (z : Fin n → V) : Prop :=
  ∃ u : V, ∀ i, ⟪u, z i⟫ < 0

/-- `u₀` is a max-margin direction: a unit vector whose margin is the largest
among all vectors of norm at most one. -/
def IsMaxMarginDir (z : Fin n → V) (u₀ : V) : Prop :=
  ‖u₀‖ = 1 ∧ ∀ u : V, ‖u‖ ≤ 1 → margin z u ≤ margin z u₀

/-- Exponential loss `(1/n) ∑ exp ⟪w, z i⟫`. -/
noncomputable def expLoss (z : Fin n → V) (w : V) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.exp ⟪w, z i⟫

/-- The gradient of the exponential loss, written out: `(1/n) ∑ exp ⟪w, z i⟫ • z i`. -/
noncomputable def gradExpLoss (z : Fin n → V) (w : V) : V :=
  (n : ℝ)⁻¹ • ∑ i, Real.exp ⟪w, z i⟫ • z i

/-- Gradient descent on the exponential loss from `0` with constant step `η`. -/
noncomputable def gdExp (z : Fin n → V) (η : ℝ) : ℕ → V
  | 0 => 0
  | t + 1 => gdExp z η t - η • gradExpLoss z (gdExp z η t)

/-- **M3a.0** `gradExpLoss` really is the gradient of `expLoss`. -/
def M3a_0 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  ∀ w : V, HasGradientAt (expLoss z) (gradExpLoss z w) w

/-- **M3a.1** On separable data the max-margin direction exists and is unique. -/
def M3a_1 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  Separable z → ∃! u₀ : V, IsMaxMarginDir z u₀

/-- **M3a.2** On separable data with `‖z i‖ ≤ 1`, the loss along gradient descent
tends to zero. -/
def M3a_2 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Tendsto (fun t => expLoss z (gdExp z η t)) atTop (𝓝 0)

/-- **M3a.3 (main theorem)** On separable data with `‖z i‖ ≤ 1`, gradient descent on the
exponential loss from `0` with constant step `0 < η ≤ 1` never returns to `0` after the
first step, and its direction converges to the max-margin direction. -/
def M3a_3 [FiniteDimensional ℝ V] (z : Fin n → V) : Prop :=
  (∀ i, ‖z i‖ ≤ 1) → Separable z → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ u₀ : V, IsMaxMarginDir z u₀ →
      (∀ t, 1 ≤ t → gdExp z η t ≠ 0) ∧
        Tendsto (fun t => (‖gdExp z η t‖)⁻¹ • gdExp z η t) atTop (𝓝 u₀)

end ImplicitBias
