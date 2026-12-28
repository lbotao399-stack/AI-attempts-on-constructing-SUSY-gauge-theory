import XuGap.MagneticSpin947
namespace XuGap.MagneticDiracSpinEnergy947
noncomputable section
open XuGap.MagneticSpin947
open scoped InnerProductSpace BigOperators
local notation "⟪" x ", " y "⟫" => @inner ℂ Spin _ x y

/-- Positive magnetic flux plane 12. Ground annihilator occupancy is
exactly slots 0,1; slots 2,3 are adjoint occupancy. -/
theorem plane12_spin_energy (a b:Spin) :
    ‖g1 a+g2 b‖^2 =
      ‖a 0+Complex.I*b 0‖^2+‖a 1+Complex.I*b 1‖^2+
      ‖-(a 2)+Complex.I*b 2‖^2+‖-(a 3)+Complex.I*b 3‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four,PiLp.add_apply]
  simp [g1,g2,sub_eq_add_neg,←neg_mul]
  have h2 : -(a 2)+Complex.I*b 2 = -(a 2 + -(Complex.I*b 2)) := by ring
  have h3 : -(a 3)+Complex.I*b 3 = -(a 3 + -(Complex.I*b 3)) := by ring
  rw [h2,h3,norm_neg,norm_neg]
  ring_nf

/-- Positive magnetic flux plane 34. Ground annihilator occupancy is
exactly slots 0,2; slots 1,3 are adjoint occupancy. -/
theorem plane34_spin_energy (a b:Spin) :
    ‖g3 a+g4 b‖^2 =
      ‖a 0+Complex.I*b 0‖^2+‖-(a 1)+Complex.I*b 1‖^2+
      ‖a 2+Complex.I*b 2‖^2+‖-(a 3)+Complex.I*b 3‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four,PiLp.add_apply]
  simp [g3,g4,sub_eq_add_neg,←neg_mul]
  have h1 : -(a 1)+Complex.I*b 1 = -(a 1 + -Complex.I*b 1) := by ring
  have h2 : -(a 2) + -Complex.I*b 2 = -(a 2+Complex.I*b 2) := by ring
  rw [h1,h2,norm_neg,norm_neg]
  ring_nf

theorem chirality_slots (v:Spin) :
    chirality v = !₂[-v 0,v 1,v 2,-v 3] := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [chirality,g1,g2,g3,g4,Complex.I_mul_I,←mul_assoc]

end
end XuGap.MagneticDiracSpinEnergy947

#print axioms XuGap.MagneticDiracSpinEnergy947.plane12_spin_energy
#print axioms XuGap.MagneticDiracSpinEnergy947.plane34_spin_energy
#print axioms XuGap.MagneticDiracSpinEnergy947.chirality_slots
