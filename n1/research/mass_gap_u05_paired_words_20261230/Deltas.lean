import PairedWords.Partial

/-! Elementary rows, sums, and coefficient conjugation. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

def point (u : Letter (Mode n a)) : Row (Mode n a) := fun v => if v = u then 1 else 0

theorem point_read (u : Letter (Mode n a)) : oneRow F (point u) = symbol F u := by
  simp [oneRow,point,ite_smul]

theorem point_anti (u : Letter (Mode n a)) : antiRow F (point u) = anti F u := by
  simp [antiRow,point,ite_smul]

theorem read_add (v w : Row (Mode n a)) : oneRow F (v + w) = oneRow F v + oneRow F w := by
  simp only [oneRow,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem anti_add (v w : Row (Mode n a)) : antiRow F (v + w) = antiRow F v + antiRow F w := by
  simp only [antiRow,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

theorem read_scale (z : ℂ) (v : Row (Mode n a)) : oneRow F (z • v) = z • oneRow F v := by
  simp only [oneRow,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]

theorem anti_scale (z : ℂ) (v : Row (Mode n a)) : antiRow F (z • v) = conj z • antiRow F v := by
  simp only [antiRow,Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum,smul_smul]

theorem read_sum {J : Type} [Fintype J] (v : J → Row (Mode n a)) :
    oneRow F (∑ j, v j) = ∑ j, oneRow F (v j) := by
  simp only [oneRow,Finset.sum_apply,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem anti_sum {J : Type} [Fintype J] (v : J → Row (Mode n a)) :
    antiRow F (∑ j, v j) = ∑ j, antiRow F (v j) := by
  simp only [antiRow,Finset.sum_apply,map_sum,Finset.sum_smul]
  rw [Finset.sum_comm]

#print axioms PairedWords.point
#print axioms PairedWords.point_read
#print axioms PairedWords.point_anti
#print axioms PairedWords.read_add
#print axioms PairedWords.anti_add
#print axioms PairedWords.read_scale
#print axioms PairedWords.anti_scale
#print axioms PairedWords.read_sum
#print axioms PairedWords.anti_sum

end PairedWords
end
