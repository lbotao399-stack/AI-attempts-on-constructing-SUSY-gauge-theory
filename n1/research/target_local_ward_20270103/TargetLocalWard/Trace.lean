import TargetLocalWard.Patch

/-! A normalized trace readout on the actual fundamental group. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
def deficit (U : SU2) : ℝ := 1 - (trace U.val).re / 2

theorem class_function (g U : SU2) : deficit (g * U * g⁻¹) = deficit U := by
  have e : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  change 1 - (trace (g.val * U.val * (g⁻¹).val)).re / 2 = _
  rw [trace_mul_comm, ← mul_assoc, e, one_mul]
  rfl

theorem deficit_arc (a : Fin 3) (t : ℝ) : deficit (arc a t) = 1 - Real.cos t := by
  have zero : trace (pauli a) = 0 := by fin_cases a <;> simp [pauli,trace_fin_two]
  simp only [deficit,arc,trace_add,trace_smul,zero,smul_eq_mul,mul_zero,add_zero]
  rw [trace_fin_two]
  simp [-Complex.ofReal_cos]
  ring

theorem deficit_one : deficit 1 = 0 := by
  simpa only [arc_zero, Real.cos_zero,sub_self] using deficit_arc 0 0

end
end TargetLocalWard

#print axioms TargetLocalWard.deficit
#print axioms TargetLocalWard.class_function
#print axioms TargetLocalWard.deficit_arc
#print axioms TargetLocalWard.deficit_one
