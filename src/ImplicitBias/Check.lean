/-
# Check: finished proofs match the frozen statements

Each `example` below says "this statement from `ImplicitBias/Spec/` is proved". If a proof
stops matching its statement, this file stops compiling and the build fails.

Proved: M1.0, M1.1, M1.2, M1.3, M1.4, M1.5 (all of M1), M3a.0, M3a.1, M3a.2, M3a.3
(all of M3a), M3b.0, M3b.1, M3b.2 (all of M3b).
-/
import ImplicitBias.M1.LS
import ImplicitBias.M1.Rate
import ImplicitBias.M1.Convergence
import ImplicitBias.M3a.Existence
import ImplicitBias.M3a.Gradient
import ImplicitBias.M3a.Descent
import ImplicitBias.M3a.Direction
import ImplicitBias.M3b.Descent
import ImplicitBias.M3b.Direction
import ImplicitBias.M3b.Gradient

namespace ImplicitBias

section M1

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

example (X : E →L[ℝ] F) (y : F) (θ : E) : M1_0 X y θ := m1_0 X y θ

example (X : E →L[ℝ] F) (y : F) : M1_1 X y := m1_1 X y

example (X : E →L[ℝ] F) (y : F) : M1_2 X y := m1_2 X y

example (X : E →L[ℝ] F) (y : F) : M1_3 X y := m1_3 X y

example (X : E →L[ℝ] F) (y : F) : M1_4 X y := m1_4 X y

example (X : E →L[ℝ] F) (y : F) : M1_5 X y := m1_5 X y

end M1

section M3a

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} [NeZero n]

example (z : Fin n → V) : M3a_0 z := m3a_0 z

example (z : Fin n → V) : M3a_1 z :=
  fun hsep => existsUnique_isMaxMarginDir_proved z hsep

example (z : Fin n → V) : M3a_2 z := m3a_2 z

example (z : Fin n → V) : M3a_3 z := m3a_3 z

example (z : Fin n → V) : M3b_0 z := m3b_0 z

example (z : Fin n → V) : M3b_1 z := m3b_1 z

example (z : Fin n → V) : M3b_2 z := m3b_2 z

end M3a

end ImplicitBias
