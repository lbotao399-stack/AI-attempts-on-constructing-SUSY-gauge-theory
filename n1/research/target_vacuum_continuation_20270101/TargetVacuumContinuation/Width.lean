import TargetVacuumContinuation.Trace
import TargetVacuumContinuation.Volume

/-! A common interval for the two actions on their physical supports. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def middle (N : ℕ+) := count N * (1 - 1/4000000)

def width (N : ℕ+) := count N / 4000000

theorem width_pos (N : ℕ+) : 0 < width N := by
  unfold width count
  positivity

theorem active_all (p : Bool) (h : IsCutoff c) {U : GaugeField N} (n : fixed p c U ≠ 0) :
    |action p U - middle N| ≤ width N := by
  rw [middle,width,← count_eq,action,Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun s hs => ?_
  by_cases k : s.2.1 < s.2.2
  · have e : c (face p s U) ≠ 0 := by
      intro z
      exact n (Finset.prod_eq_zero hs (by rw [if_pos k,z]))
    simp only [if_pos k,one_mul]
    exact active h e
  · simp [k]

/-- A bounded extension from the support, with no effect on any weighted reading. -/
def centered (p : Bool) (U : GaugeField N) :=
  max (-(width N)) (min (action p U - middle N) (width N))

theorem centered_cont (p : Bool) : Continuous (centered (N := N) p) :=
  continuous_const.max (((action_cont p).sub continuous_const).min continuous_const)

theorem centered_le (p : Bool) (U : GaugeField N) : |centered p U| ≤ width N := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (neg_le_self (width_pos _).le) (min_le_right _ _)⟩

theorem on_support (p : Bool) (h : IsCutoff c) {U : GaugeField N} (n : fixed p c U ≠ 0) :
    centered p U = action p U - middle N := by
  have e := abs_le.mp (active_all p h n)
  rw [centered, min_eq_left e.2, max_eq_right e.1]

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.middle
#print axioms TargetVacuumContinuation.width
#print axioms TargetVacuumContinuation.width_pos
#print axioms TargetVacuumContinuation.active_all
#print axioms TargetVacuumContinuation.centered
#print axioms TargetVacuumContinuation.centered_cont
#print axioms TargetVacuumContinuation.centered_le
#print axioms TargetVacuumContinuation.on_support
