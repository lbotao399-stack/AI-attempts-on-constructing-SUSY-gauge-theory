import TargetVacuumContinuation.Cutoff

/-! The active Wilson plaquette has quadratic loss in the original cutoff width. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
open Matrix

theorem trace_deficit (g : SU2) :
    (trace (star (g.val - 1) * (g.val - 1))).re = 4 * (1 - half g) := by
  have h : star g.val * g.val = 1 := (mem_specialUnitaryGroup_iff.mp g.property).1.1
  have a : (trace (star g.val)).re = (trace g.val).re := by
    simp [trace_fin_two, star_eq_conjTranspose]
  rw [star_sub,star_one,sub_mul,mul_sub,mul_one,h,one_mul,
    trace_sub,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,a,half]
  norm_num
  ring

theorem two_trace (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (trace B).re ≤ 2 * ‖B‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [trace_fin_two,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (YM.CF.norm_entry B 0 0)
    (YM.CF.norm_entry B 1 1))

theorem half_cost (g : SU2) : 1 - half g ≤ ‖g.val - 1‖^2 / 2 := by
  have h := two_trace (star (g.val - 1) * (g.val - 1))
  rw [trace_deficit, CStarRing.norm_star_mul_self] at h
  linarith

theorem active {c : SU2 → ℝ} (h : IsCutoff c) {g : SU2} (n : c g ≠ 0) :
    |half g - (1 - 1/4000000)| ≤ 1/4000000 := by
  have a := half_cost g
  have b := pow_le_pow_left₀ (norm_nonneg _) (h.small g n) 2
  have d := (le_abs_self _).trans (half_le g)
  rw [abs_le]
  constructor <;> linarith

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.trace_deficit
#print axioms TargetVacuumContinuation.two_trace
#print axioms TargetVacuumContinuation.half_cost
#print axioms TargetVacuumContinuation.active
