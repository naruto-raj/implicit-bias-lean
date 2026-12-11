/-
# Check: finished proofs match the frozen statements

Each `example` below says "this statement from `ImplicitBias/Spec/` is proved". If a proof
stops matching its statement, this file stops compiling and the build fails.

Proved: M1.0, M1.1, M1.2, M1.3, M1.4, M1.5 (all of M1), M3a.0, M3a.1, M3a.2, M3a.3
(all of M3a), M3b.0, M3b.1, M3b.2 (all of M3b), M3c.0, M3c.1, M3c.2, M3c.3, M3c.4, M3c.5, M3c.6 (all of M3c),
M3d.0, M3d.1, M3d.2, M3d.3 (all of M3d), M3e.0, M3e.1, M3e.2, M3e.3 (all of M3e),
M3f.0, M3f.1, M3f.2 (all of M3f).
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
import ImplicitBias.M3c.Rates
import ImplicitBias.M3c.ExpFrom
import ImplicitBias.M3c.LogisticFrom
import ImplicitBias.M3d.Scaling
import ImplicitBias.M3d.LogisticScaling
import ImplicitBias.M3e.Wide
import ImplicitBias.M3f.Sharp
import ImplicitBias.M3g.Basic
import ImplicitBias.M3g.Instances
import ImplicitBias.M3g.Logistic
import ImplicitBias.M3g.Descent
import ImplicitBias.M3g.Direction
import ImplicitBias.M3h.Smooth
import ImplicitBias.M3h.Descent
import ImplicitBias.M3h.Direction
import ImplicitBias.M3i.Rates
import ImplicitBias.M3j.Certificate
import ImplicitBias.M3j.Ray
import ImplicitBias.M3k.Duality
import ImplicitBias.M3l.Loss
import ImplicitBias.M3l.Growth
import ImplicitBias.M3l.Remainder
import ImplicitBias.M3m.Static
import ImplicitBias.M3m.Dynamic
import ImplicitBias.M3m.Main
import ImplicitBias.M3n.Tail
import ImplicitBias.M3n.Rates
import ImplicitBias.M3n.Growth
import ImplicitBias.M3n.Remainder
import ImplicitBias.M3n.Corollaries
import ImplicitBias.M3o.Main
import ImplicitBias.M3p.Main
import ImplicitBias.M3q.Logistic
import ImplicitBias.M3q.Descent
import ImplicitBias.M3q.Main
import ImplicitBias.M3q.Corollaries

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

example (z : Fin n → V) : M3c_0 z := m3c_0 z

example (z : Fin n → V) : M3c_1 z := m3c_1 z

example (z : Fin n → V) : M3c_2 z := m3c_2 z

example (z : Fin n → V) : M3c_3 z := m3c_3 z

example (z : Fin n → V) : M3c_4 z := m3c_4 z

example (z : Fin n → V) : M3c_5 z := m3c_5 z

example (z : Fin n → V) : M3c_6 z := m3c_6 z

example (z : Fin n → V) : M3d_0 z := m3d_0 z

example (z : Fin n → V) : M3d_1 z := m3d_1 z

example (z : Fin n → V) : M3d_2 z := m3d_2 z

example (z : Fin n → V) : M3d_3 z := m3d_3 z

example (z : Fin n → V) : M3e_0 z := m3e_0 z

example (z : Fin n → V) : M3e_1 z := m3e_1 z

example (z : Fin n → V) : M3e_2 z := m3e_2 z

example (z : Fin n → V) : M3e_3 z := m3e_3 z

example (z : Fin n → V) : M3f_0 z := m3f_0 z

example (z : Fin n → V) : M3f_1 z := m3f_1 z

example (z : Fin n → V) : M3f_2 z := m3f_2 z

example (z : Fin n → V) : M3g_0 z := m3g_0 z

example (z : Fin n → V) : M3g_1 z := m3g_1 z

example : M3g_2 := m3g_2

example : M3g_3 := m3g_3

example : M3g_4 := m3g_4

example (z : Fin n → V) : M3g_5 z := m3g_5 z

example (z : Fin n → V) : M3h_0 z := m3h_0 z

example (z : Fin n → V) : M3h_1 z := m3h_1 z

example : M3h_2 := m3h_2

example : M3h_3 := m3h_3

example (z : Fin n → V) : M3i_0 z := m3i_0 z

example (z : Fin n → V) : M3i_1 z := m3i_1 z

example (z : Fin n → V) : M3i_2 z := m3i_2 z

example (z : Fin n → V) : M3i_3 z := m3i_3 z

example (z : Fin n → V) : M3j_0 z := m3j_0 z

example (z : Fin n → V) : M3j_1 z := m3j_1 z

example (z : Fin n → V) : M3j_2 z := m3j_2 z

example (z : Fin n → V) : M3k_0 z := m3k_0 z

example (z : Fin n → V) : M3k_1 z := m3k_1 z

example (z : Fin n → V) : M3l_0 z := m3l_0 z

example (z : Fin n → V) : M3l_1 z := m3l_1 z

example (z : Fin n → V) : M3l_2 z := m3l_2 z

example (z : Fin n → V) : M3l_3 z := m3l_3 z

example (z : Fin n → V) : M3l_4 z := m3l_4 z

example (z : Fin n → V) : M3m_0 z := m3m_0 z

example (z : Fin n → V) : M3m_1 z := m3m_1 z

example (z : Fin n → V) : M3m_2 z := m3m_2 z

example (z : Fin n → V) : M3m_3 z := m3m_3 z

example : M3n_0 := m3n_0

example (z : Fin n → V) : M3n_1 z := m3n_1 z

example (z : Fin n → V) : M3n_2 z := m3n_2 z

example (z : Fin n → V) : M3n_3 z := m3n_3 z

example (z : Fin n → V) : M3n_4 z := m3n_4 z

example (z : Fin n → V) : M3n_5 z := m3n_5 z

example (z : Fin n → V) : M3n_6 z := m3n_6 z

example (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (m : ℕ) [NeZero m] : M3o_0 W m := m3o_0 W m

example (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (m : ℕ) [NeZero m] : M3o_1 W m := m3o_1 W m

example (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (m : ℕ) [NeZero m] : M3o_2 W m := m3o_2 W m

example (z : Fin n → V) : M3p_0 z := m3p_0 z

example (z : Fin n → V) : M3p_1 z := m3p_1 z

example (z : Fin n → V) : M3p_2 z := m3p_2 z

example (z : Fin n → V) : M3p_3 z := m3p_3 z

example : M3q_0 := m3q_0

example (z : Fin n → V) : M3q_1 z := m3q_1 z

example (z : Fin n → V) : M3q_2 z := m3q_2 z

example (z : Fin n → V) : M3q_3 z := m3q_3 z

example (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (m : ℕ) [NeZero m] : M3q_4 W m := m3q_4 W m

example (z : Fin n → V) : M3q_5 z := m3q_5 z

end M3a

end ImplicitBias
