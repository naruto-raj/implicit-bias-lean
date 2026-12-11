/-
# Audit: which axioms do the main theorems depend on?

`#print axioms` lists every axiom a proof uses. The expected answer for each line below is
the three standard axioms of Lean/Mathlib and nothing else:
`propext`, `Classical.choice`, `Quot.sound`.
If `sorryAx` (an unfinished proof) or any other name shows up, something is wrong.
The output appears in the build log of this file.
-/
import ImplicitBias.M1.LS
import ImplicitBias.M1.Rate
import ImplicitBias.M1.Convergence
import ImplicitBias.M3a.Gradient
import ImplicitBias.M3a.Direction
import ImplicitBias.M3b.Gradient
import ImplicitBias.M3b.Direction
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

#print axioms m1_0
#print axioms m1_1
#print axioms m1_2
#print axioms m1_3
#print axioms m1_4
#print axioms m1_5
#print axioms m3a_0
#print axioms existsUnique_isMaxMarginDir_proved
#print axioms m3a_2
#print axioms m3a_3
#print axioms m3b_0
#print axioms m3b_1
#print axioms m3b_2
#print axioms m3c_0
#print axioms m3c_1
#print axioms m3c_2
#print axioms m3c_3
#print axioms m3c_4
#print axioms m3c_5
#print axioms m3c_6
#print axioms m3d_0
#print axioms m3d_1
#print axioms m3d_2
#print axioms m3d_3
#print axioms m3e_0
#print axioms m3e_1
#print axioms m3e_2
#print axioms m3e_3
#print axioms m3f_0
#print axioms m3f_1
#print axioms m3f_2
#print axioms m3g_0
#print axioms m3g_1
#print axioms m3g_2
#print axioms m3g_3
#print axioms m3g_4
#print axioms m3g_5
#print axioms m3h_0
#print axioms m3h_1
#print axioms m3h_2
#print axioms m3h_3
#print axioms m3i_0
#print axioms m3i_1
#print axioms m3i_2
#print axioms m3i_3
#print axioms m3j_0
#print axioms m3j_1
#print axioms m3j_2
#print axioms m3k_0
#print axioms m3k_1
#print axioms m3l_0
#print axioms m3l_1
#print axioms m3l_2
#print axioms m3l_3
#print axioms m3l_4
#print axioms m3m_0
#print axioms m3m_1
#print axioms m3m_2
#print axioms m3m_3
#print axioms m3n_0
#print axioms m3n_1
#print axioms m3n_2
#print axioms m3n_3
#print axioms m3n_4
#print axioms m3n_5
#print axioms m3n_6
#print axioms m3o_0
#print axioms m3o_1
#print axioms m3o_2
#print axioms m3p_0
#print axioms m3p_1
#print axioms m3p_2
#print axioms m3p_3
#print axioms m3q_0
#print axioms m3q_1
#print axioms m3q_2
#print axioms m3q_3
#print axioms m3q_4
#print axioms m3q_5

end ImplicitBias
