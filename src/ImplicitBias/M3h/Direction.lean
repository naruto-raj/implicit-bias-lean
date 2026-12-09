/-
# M3h proofs, part 3: the direction converges from any starting point (M3h.1)

By M3h.0 the loss tends to zero, so at some step `T` the three conditions of M3g hold.
Gradient descent from `w₀`, read from step `T` on, is gradient descent from `w_T`
(`gdGenFrom_add`). M3g.1 applies to it, and shifting the index back changes neither "nonzero
from some step on" nor the limit of the direction.
-/
import ImplicitBias.M3g.Direction
import ImplicitBias.M3h.Descent

open Filter Topology

namespace ImplicitBias

/-- If `R (A + B + C) < 1` with everything nonnegative, then `A R ≤ 1`, `B R ≤ 1`, `C R ≤ 3`. -/
theorem three_le_of_lt {A B C R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : R * (A + B + C) < 1) : A * R ≤ 1 ∧ B * R ≤ 1 ∧ C * R ≤ 3 := by
  have h1 := mul_nonneg hA hR
  have h2 := mul_nonneg hB hR
  have h3 := mul_nonneg hC hR
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {n : ℕ}

/-- Gradient descent from `w₀`, read from step `T` on, is gradient descent from `w_T`. -/
theorem gdGenFrom_add (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) (T t : ℕ) :
    gdGenFrom φ' z η w₀ (T + t) = gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show gdGenFrom φ' z η w₀ (T + t + 1)
      = gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) (t + 1)
    rw [gdGenFrom_succ, gdGenFrom_succ, ih]

theorem gdGenFrom_add' (φ' : ℝ → ℝ) (z : Fin n → V) (η : ℝ) (w₀ : V) (T t : ℕ) :
    gdGenFrom φ' z η (gdGenFrom φ' z η w₀ T) t = gdGenFrom φ' z η w₀ (t + T) := by
  rw [Nat.add_comm t T, gdGenFrom_add]

/-- **M3h.1 is proved.** -/
theorem m3h_1 [NeZero n] [FiniteDimensional ℝ V] (z : Fin n → V) : M3h_1 z :=
  fun φ φ' a c K β h hβ hsm hz hsep w₀ η hη hηβ u₀ hu₀ => by
    obtain ⟨u₁, hu₁, hγ₁⟩ := exists_isMaxMarginDir z hsep
    have hγ : 0 < margin z u₀ := lt_of_lt_of_le hγ₁ (hu₀.2 u₁ (le_of_eq hu₁.1))
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have htend := tendsto_genLoss_gdGenFrom_of_smooth h hβ hsm z hz hu₀ hγ hη hηβ w₀
    have hA : 0 ≤ 2 * c * (n : ℝ) := mul_nonneg (mul_nonneg (by norm_num) h.c_nonneg) hn
    have hB : 0 ≤ 2 * η := by linarith
    have hC : 0 ≤ 8 * K * η := mul_nonneg (mul_nonneg (by norm_num) h.K_nonneg) hη.le
    have hS : 0 < 2 * c * (n : ℝ) + 2 * η + 8 * K * η := by linarith
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend
      (1 / (2 * c * (n : ℝ) + 2 * η + 8 * K * η)) (div_pos one_pos hS)
    have h1 : dist (genLoss φ z (gdGenFrom φ' z η w₀ T)) 0
        < 1 / (2 * c * (n : ℝ) + 2 * η + 8 * K * η) := hT T (le_refl T)
    rw [Real.dist_eq, sub_zero] at h1
    have h3 := (lt_div_iff₀ hS).mp (lt_of_le_of_lt (le_abs_self _) h1)
    obtain ⟨hc, h2, hK⟩ := three_le_of_lt hA hB hC
      (genLoss_pos h z (gdGenFrom φ' z η w₀ T)).le h3
    have hres := m3g_1 z φ φ' a c K h hz hsep (gdGenFrom φ' z η w₀ T) η hη hc h2 hK u₀ hu₀
    simp only [gdGenFrom_add'] at hres
    obtain ⟨⟨T', hT'⟩, hdir⟩ := hres
    refine ⟨⟨T' + T, fun t ht => ?_⟩, ?_⟩
    · have e : t - T + T = t := Nat.sub_add_cancel (by omega)
      have hne : gdGenFrom φ' z η w₀ (t - T + T) ≠ 0 := hT' (t - T) (by omega)
      rwa [e] at hne
    · exact (tendsto_add_atTop_iff_nat
        (f := fun t => (‖gdGenFrom φ' z η w₀ t‖)⁻¹ • gdGenFrom φ' z η w₀ t) T).mp hdir

end ImplicitBias
