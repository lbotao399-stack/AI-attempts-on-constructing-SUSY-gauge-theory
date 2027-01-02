import TargetLocalWard.Volume
import TargetLocalWard.Field

/-! A second chart using a single exponential of the full Lie algebra element on each link. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
def lie (v : Fin 3 → ℝ) : Two := ∑ a, (Complex.I * (v a : ℂ)) • pauli a

theorem skew (v : Fin 3 → ℝ) : star (lie v) = -lie v := by
  simp only [lie,star_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [StarModule.star_smul,pauli_adjoint,star_mul',Complex.star_def,
    Complex.conj_I,Complex.conj_ofReal,neg_mul,neg_smul]

theorem trace_lie (v : Fin 3 → ℝ) : (lie v).trace = 0 := by
  have h (a : Fin 3) : (pauli a).trace = 0 := by
    fin_cases a <;> simp [pauli,trace_fin_two]
  simp [lie,trace_sum,trace_smul,h]

def rotation (v : Fin 3 → ℝ) : SU2 := by
  refine ⟨NormedSpace.exp (lie v), mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr ?_,traceless_det _ (trace_lie v)⟩⟩
  let +nondep : NormedAlgebra ℚ Two := .restrictScalars ℚ ℂ Two
  rw [NormedSpace.star_exp,skew,← NormedSpace.exp_add_of_commute (Commute.refl (lie v)).neg_right,
    add_neg_cancel,NormedSpace.exp_zero]

def exponentiate (x : Frame N) : GaugeField N := fun e => rotation (fun a => x a e)

theorem expo_zero : exponentiate (0 : Frame N) = 1 := by
  funext e
  apply Subtype.ext
  change NormedSpace.exp (lie (fun _ => 0)) = (1 : Two)
  simp [lie]

end
end TargetLocalWard

#print axioms TargetLocalWard.lie
#print axioms TargetLocalWard.skew
#print axioms TargetLocalWard.trace_lie
#print axioms TargetLocalWard.rotation
#print axioms TargetLocalWard.exponentiate
#print axioms TargetLocalWard.expo_zero
