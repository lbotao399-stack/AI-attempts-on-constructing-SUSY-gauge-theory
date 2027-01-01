import TargetBareClover.Forward

/-! A genuine infinite-lattice configuration changing a single outer edge. The plaquette colour signal has unit amplitude. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open Complex Matrix

def phaseLink : SU2 :=
  ⟨!![I,0;0,-I], by
    rw [mem_specialUnitaryGroup_iff]
    constructor
    · rw [mem_unitaryGroup_iff]
      ext i j
      simp only [star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp
    · simp [det_fin_two]⟩

theorem phase_signal : signal 2 phaseLink = 1 := by
  rw [signal]
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,phaseLink]
  rw [div_eq_iff (by simp : (2 : ℂ)*I ≠ 0)]
  simp [pauli]
  ring

theorem zero_signal (a : Fin 3) : signal a 1 = 0 := by
  have h := signal_inv a 1
  rw [inv_one] at h
  linear_combination h / 2

def outer (i j : Fin 4) : Point × Fin 4 := (1 + Pi.single i 1, j)

def pulse (i j : Fin 4) (g : SU2) : Links :=
  fun e => if e = outer i j then g else 1

end
end TargetBareClover

#print axioms TargetBareClover.phaseLink
#print axioms TargetBareClover.phase_signal
#print axioms TargetBareClover.zero_signal
#print axioms TargetBareClover.outer
#print axioms TargetBareClover.pulse
