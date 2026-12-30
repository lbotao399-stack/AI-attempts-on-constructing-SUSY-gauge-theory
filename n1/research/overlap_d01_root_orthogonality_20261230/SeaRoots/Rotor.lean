import SeaRoots.Axes

/-! An exact rotation of the three coordinate axes in the charged basis. Its entries are Gaussian rationals. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows

open Complex

def motor : Mat2 := !![(1+I)/2,(1+I)/2;(-1+I)/2,(1-I)/2]

theorem motor_unit : star motor * motor = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [motor,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.star_apply,map_ofNat] <;>
    ring_nf <;> norm_num [I_sq]

theorem motor_det : motor.det = 1 := by
  norm_num [motor,Matrix.det_fin_two]
  ring_nf
  norm_num [I_sq]

def rotor : SU2 :=
  ⟨⟨motor, Matrix.mem_unitaryGroup_iff'.mpr motor_unit⟩,motor_det⟩

theorem cycle_color (a : Fin 3) :
    fundamental rotor * colorBasis (a+1) * star (fundamental rotor) = colorBasis a := by
  change motor * colorBasis (a+1) * star motor = _
  fin_cases a
  all_goals
    first
    | change motor * colorBasis 1 * star motor = colorBasis 0
    | change motor * colorBasis 2 * star motor = colorBasis 1
    | change motor * colorBasis 0 * star motor = colorBasis 2
  all_goals ext i j
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals norm_num [motor,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,map_ofNat]
  all_goals ring_nf
  all_goals norm_num [I_sq]
  all_goals ring

#print axioms XuGap.SeaRoots.motor
#print axioms XuGap.SeaRoots.motor_unit
#print axioms XuGap.SeaRoots.motor_det
#print axioms XuGap.SeaRoots.rotor
#print axioms XuGap.SeaRoots.cycle_color

end XuGap.SeaRoots
