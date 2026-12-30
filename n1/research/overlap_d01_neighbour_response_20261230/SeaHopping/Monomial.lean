import SeaHopping.Orient

/-! Compute the unique nonzero Weyl entry in each row of each actual Euclidean gamma matrix. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew

def otherSpin (μ i : Fin 4) : Fin 4 := if μ.val < 2 then ![3,2,1,0] i else ![2,3,0,1] i

def phase (μ i : Fin 4) : ℂ := gammaSpin μ i (otherSpin μ i)

theorem spin_formula (μ i l : Fin 4) :
    gammaSpin μ i l = if otherSpin μ i = l then phase μ i else 0 := by
  fin_cases μ <;> fin_cases i <;> fin_cases l <;> rfl

theorem phase_unit (μ i : Fin 4) : ‖phase μ i‖ = 1 := by
  fin_cases μ <;> fin_cases i <;>
    first | exact norm_one | exact (norm_neg (1:ℂ)).trans norm_one
          | exact Complex.norm_I | exact (norm_neg Complex.I).trans Complex.norm_I

theorem spin_flip (μ i : Fin 4) : signSpin (otherSpin μ i) = -signSpin i := by
  fin_cases μ <;> fin_cases i <;> first | rfl | exact (neg_neg (1:ℝ)).symm

#print axioms XuGap.SeaHopping.otherSpin
#print axioms XuGap.SeaHopping.phase
#print axioms XuGap.SeaHopping.spin_formula
#print axioms XuGap.SeaHopping.phase_unit
#print axioms XuGap.SeaHopping.spin_flip

end XuGap.SeaHopping
