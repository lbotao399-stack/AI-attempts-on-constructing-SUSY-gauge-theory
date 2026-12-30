import SectorFourth.Donor

/-! The inverse charge picks one column, with the sign fixed by the two chiral blocks. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open scoped Matrix

theorem components (y : Position) (i j : Fin 4) :
    donorEntry y i j =
      (y 0:ℂ) * (gammaSpin 3 * (-chargeSpin)) i j -
      (y 1:ℂ) * (gammaSpin 0 * (-chargeSpin)) i j -
      (y 2:ℂ) * (gammaSpin 1 * (-chargeSpin)) i j -
      (y 3:ℂ) * (gammaSpin 2 * (-chargeSpin)) i j := by
  rw [donorEntry, Fin.sum_univ_four]
  change (y 0:ℂ) * (gammaSpin 3 * (-chargeSpin)) i j +
      ((-y 1:ℝ):ℂ) * (gammaSpin 0 * (-chargeSpin)) i j +
      ((-y 2:ℝ):ℂ) * (gammaSpin 1 * (-chargeSpin)) i j +
      ((-y 3:ℝ):ℂ) * (gammaSpin 2 * (-chargeSpin)) i j = _
  push_cast
  ring

theorem column0 (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (M * (-chargeSpin)) i 0 = -M i 1 := by
  rw [chargeSpin_literal]
  simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem column1 (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (M * (-chargeSpin)) i 1 = M i 0 := by
  rw [chargeSpin_literal]
  simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem column2 (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (M * (-chargeSpin)) i 2 = M i 3 := by
  rw [chargeSpin_literal]
  simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem column3 (M : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    (M * (-chargeSpin)) i 3 = -M i 2 := by
  rw [chargeSpin_literal]
  simp [Matrix.mul_apply,Fin.sum_univ_succ]

#print axioms SectorFourth.components
#print axioms SectorFourth.column0
#print axioms SectorFourth.column1
#print axioms SectorFourth.column2
#print axioms SectorFourth.column3

end SectorFourth
end
