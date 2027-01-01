import TargetVacuumContinuation.Wilson

/-! Separate the fixed plaquette cutoff from the bare exponential, retaining its exact support. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
variable {N : ℕ+} {c : SU2 → ℝ}

def fixed (p : Bool) (c : SU2 → ℝ) (U : GaugeField N) : ℝ :=
  ∏ s : Lattice N × Fin 4 × Fin 4, if s.2.1 < s.2.2 then c (face p s U) else 1

theorem fixed_cont (p : Bool) (h : IsCutoff c) : Continuous (fixed (N := N) p c) := by
  obtain ⟨k, hk, e⟩ := h.smooth
  refine continuous_finsetProd _ fun s _ => ?_
  split_ifs
  · simp_rw [e]
    exact hk.continuous.comp (Complex.continuous_re.comp
      (Continuous.matrix_trace (continuous_subtype_val.comp (face_cont p s))))
  · exact continuous_const

theorem fixed_nonneg (p : Bool) (h : IsCutoff c) (U : GaugeField N) : 0 ≤ fixed p c U := by
  refine Finset.prod_nonneg fun s _ => ?_
  split_ifs
  · exact h.nonneg _
  · exact zero_le_one

theorem factor (p : Bool) (β : ℝ) (c : SU2 → ℝ) (U : GaugeField N) :
    (if p then twistedWeight β c U else wilsonWeight β c U) =
      Real.exp (β * action p U) * fixed p c U := by
  unfold action fixed half
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true, wilsonWeight, twistedWeight]
  all_goals
    refine Finset.prod_congr rfl fun s _ => ?_
    split_ifs
    · rw [div_mul_eq_mul_div, mul_div_assoc]
      rfl
    · simp

theorem regular (p : Bool) (h : IsCutoff c) {U : GaugeField (N*2)} (e : fixed p c U ≠ 0) :
    Regular (fermionLinks U) := by
  have k := factor p 0 c U
  rw [zero_mul, Real.exp_zero, one_mul] at k
  cases p
  · exact (wilsonFamily N 0 h).regular U (fun z => e (k.symm.trans z))
  · exact twisted_regular (β := 0) h (fun z => e (k.symm.trans z))

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.fixed
#print axioms TargetVacuumContinuation.fixed_cont
#print axioms TargetVacuumContinuation.fixed_nonneg
#print axioms TargetVacuumContinuation.factor
#print axioms TargetVacuumContinuation.regular
