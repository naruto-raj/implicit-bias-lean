/-
# M3a proofs, part 1: basic facts about the margin

Proof work towards `docs/proof-M3a.md`. The statements in `ImplicitBias/Spec/M3a.lean`
are still a DRAFT; if they change on review, these lemmas may need adjusting.

The margin `margin z w = min_i (-⟪w, z i⟫)` is a minimum of linear functions of `w`,
so it is superadditive and positively homogeneous. These are the facts behind
"concave" and `m(c w) = c m(w)` in the paper proof (Setting, Lemma A).
-/
import ImplicitBias.Spec.M3a

open scoped RealInnerProductSpace

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- The margin is below every individual value `-⟪w, z i⟫`. -/
theorem margin_le (z : Fin n → V) (w : V) (i : Fin n) : margin z w ≤ -⟪w, z i⟫ := by
  unfold margin
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- A number is below the margin iff it is below every value `-⟪w, z i⟫`. -/
theorem le_margin_iff (z : Fin n → V) (w : V) (a : ℝ) :
    a ≤ margin z w ↔ ∀ i, a ≤ -⟪w, z i⟫ := by
  constructor
  · intro h i
    exact le_trans h (margin_le z w i)
  · intro h
    unfold margin
    exact (Finset.le_inf'_iff _ _).mpr fun i _ => h i

/-- The margin is superadditive (it is a minimum of linear functions). -/
theorem margin_add_le (z : Fin n → V) (u v : V) :
    margin z u + margin z v ≤ margin z (u + v) := by
  rw [le_margin_iff]
  intro i
  have h1 := margin_le z u i
  have h2 := margin_le z v i
  rw [inner_add_left]
  linarith

/-- Scaling by `c ≥ 0` scales the margin by at least `c`. -/
theorem mul_margin_le_margin_smul (z : Fin n → V) (w : V) {c : ℝ} (hc : 0 ≤ c) :
    c * margin z w ≤ margin z (c • w) := by
  rw [le_margin_iff]
  intro i
  have h := mul_le_mul_of_nonneg_left (margin_le z w i) hc
  rw [mul_neg] at h
  rw [real_inner_smul_left]
  exact h

end ImplicitBias
