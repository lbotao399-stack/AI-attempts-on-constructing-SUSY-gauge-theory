import TargetThinPolynomials.Peel

/-! Control of every finite set of lattice points, with a single charge for the origin. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
theorem on_cube {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ z ∈ cube n, coverWeight a (rad z) ≤
      a^4 + 80 * (1 - 1 / (1 + a*n)) := by
  induction n with
  | zero =>
    have e : ∑ z ∈ cube 0, coverWeight a (rad z) = ∑ _z ∈ cube 0, a^4 :=
      Finset.sum_congr rfl fun z hz => by
        rw [Nat.eq_zero_of_le_zero (mem_cube.mp hz)]
        simp [coverWeight]
    rw [e, Finset.sum_const, nsmul_eq_mul, card_cube]
    simp
  | succ n ih =>
    have e : ∑ z ∈ cube (n+1) \ cube n, coverWeight a (rad z) =
        ∑ _z ∈ cube (n+1) \ cube n, coverWeight a (n+1) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mem_sdiff, mem_cube, mem_cube] at hz
      rw [show rad z = n + 1 by omega]
    have d := mul_le_mul_of_nonneg_right (shell_card n) (coverWeight_nonneg ha (n+1))
    rw [← Finset.sum_sdiff (cube_step n), e, Finset.sum_const, nsmul_eq_mul, Nat.cast_succ]
    linarith only [d.trans (step_coverWeight ha n), ih]

theorem on_subset {a : ℝ} (ha : 0 < a) (s : Finset Point4) :
    ∑ z ∈ s, coverWeight a (rad z) ≤ a^4 + 80 := by
  let n := s.sup rad
  have sub : s ⊆ cube n := fun z hz => mem_cube.mpr (Finset.le_sup hz)
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => coverWeight_nonneg ha _)).trans ((on_cube ha n).trans ?_)
  have h : 0 ≤ 1 / (1 + a*n) := by positivity
  linarith only [h]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.on_cube
#print axioms TargetThinPolynomials.on_subset
