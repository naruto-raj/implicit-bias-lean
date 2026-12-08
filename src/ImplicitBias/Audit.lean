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

end ImplicitBias
