import TargetBareClover.Face

/-! The signed Pauli coefficient changes sign under path reversal and is real. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

def signal (a : Fin 3) (u : SU2) : ℂ :=
  trace (pauli a * u.val) / (2 * I)

theorem trace_inv (a : Fin 3) (u : SU2) :
    trace (pauli a * (u⁻¹).val) = -trace (pauli a * u.val) := by
  rw [inv_link,adjugate_fin_two]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases a <;> simp [pauli] <;> ring

theorem signal_inv (a : Fin 3) (u : SU2) :
    signal a u⁻¹ = - signal a u := by
  rw [signal,trace_inv,neg_div]
  rfl

theorem pauli_self (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauli,conjTranspose_apply]

theorem signal_real (a : Fin 3) (u : SU2) :
    conj (signal a u) = signal a u := by
  have hi : u.valᴴ = (u⁻¹).val := by rfl
  have h : conj (trace (pauli a * u.val)) = - trace (pauli a * u.val) := by
    rw [starRingEnd_apply, ← trace_conjTranspose,conjTranspose_mul,pauli_self,hi,
      trace_mul_comm, trace_inv]
  simp only [signal,map_div₀,h,map_mul,map_ofNat,conj_I,mul_neg,neg_div_neg_eq]

end
end TargetBareClover

#print axioms TargetBareClover.signal
#print axioms TargetBareClover.trace_inv
#print axioms TargetBareClover.signal_inv
#print axioms TargetBareClover.pauli_self
#print axioms TargetBareClover.signal_real
