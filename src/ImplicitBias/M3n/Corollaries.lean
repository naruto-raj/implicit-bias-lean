/-
# M3n proofs, part 7: the step sizes covered (M3n.4, M3n.5, M3n.6)

M3n.3 holds whenever the loss tends to zero along gradient descent. That hypothesis is
discharged here by results already proved:

* M3n.4, logistic loss: M3f.0 (`η · L < 8`), with the class membership M3g.3 and the
  consistency statement M3g.5;
* M3n.5, smooth losses in the class: M3h.0 (`η · β < 2`);
* M3n.6, exponential loss: M3c.3 (`η · R(w₀) ≤ 1`), with M3g.2 and M3g.5.
-/
import ImplicitBias.M3n.Remainder
import ImplicitBias.M3c.ExpFrom
import ImplicitBias.M3f.Sharp
import ImplicitBias.M3g.Basic
import ImplicitBias.M3g.Instances
import ImplicitBias.M3g.Logistic
import ImplicitBias.M3h.Descent

open Filter Topology

namespace ImplicitBias

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ} [NeZero n]

/-- **M3n.4 is proved.** -/
theorem m3n_4 [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_4 z := by
  unfold M3n_4
  intro hz hsep L hL w₀ η hη hηL u₀ hu₀ α hα hrep hsl hpos
  obtain ⟨_, _, e3, e4⟩ := m3g_5 z
  have htend' := m3f_0 z L hL hsep w₀ η hη hηL
  have hfun : (fun t => genLoss (fun s => Real.log (1 + Real.exp s)) z
        (gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t))
      = fun t => logisticLoss z (gdLogisticFrom z η w₀ t) :=
    funext fun t => by simp only [e4, e3]
  have htend : Tendsto (fun t => genLoss (fun s => Real.log (1 + Real.exp s)) z
      (gdGenFrom (fun s => Real.exp s / (1 + Real.exp s)) z η w₀ t)) atTop (𝓝 0) := by
    rw [hfun]
    exact htend'
  obtain ⟨D, hD⟩ := m3n_3 z (fun s => Real.log (1 + Real.exp s))
    (fun s => Real.exp s / (1 + Real.exp s)) (1 / 2) 1 1 m3g_3 hz hsep w₀ η hη htend
    u₀ hu₀ α hα hrep hsl hpos
  refine ⟨D, fun t ht => ?_⟩
  have h := hD t ht
  rw [e4] at h
  exact h

/-- **M3n.5 is proved.** -/
theorem m3n_5 [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_5 z := by
  unfold M3n_5
  intro φ φ' a c K β h hβ hsm hz hsep w₀ η hη hηβ u₀ hu₀ α hα hrep hsl hpos
  have htend := m3h_0 z φ φ' a c K β h hβ hsm hz hsep w₀ η hη hηβ
  exact m3n_3 z φ φ' a c K h hz hsep w₀ η hη htend u₀ hu₀ α hα hrep hsl hpos

/-- **M3n.6 is proved.** -/
theorem m3n_6 [FiniteDimensional ℝ V] (z : Fin n → V) : M3n_6 z := by
  unfold M3n_6
  intro hz hsep w₀ η hη hstep u₀ hu₀ α hα hrep hsl hpos
  obtain ⟨e1, e2, _, _⟩ := m3g_5 z
  have htend' := m3c_3 z hz hsep w₀ η hη hstep
  have hfun : (fun t => genLoss Real.exp z (gdGenFrom Real.exp z η w₀ t))
      = fun t => expLoss z (gdExpFrom z η w₀ t) :=
    funext fun t => by simp only [e2, e1]
  have htend : Tendsto (fun t => genLoss Real.exp z (gdGenFrom Real.exp z η w₀ t))
      atTop (𝓝 0) := by
    rw [hfun]
    exact htend'
  obtain ⟨D, hD⟩ := m3n_3 z Real.exp Real.exp 1 0 1 m3g_2 hz hsep w₀ η hη htend
    u₀ hu₀ α hα hrep hsl hpos
  refine ⟨D, fun t ht => ?_⟩
  have h := hD t ht
  rw [e2] at h
  exact h

end ImplicitBias
