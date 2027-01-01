import B7ActualOldRHSXiPhysicalCellDecoder432
import XuGap.ActualSU2HaarU01

/-! Actual SU2 charge bit on repaired frame candidates.
Complex conjugation is inner by the fixed real determinant-one
matrix J=[[0,1],[-1,0]]. Transport the entire original
reference net ordering with inside-cell coordinate map and
this actual involution. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851
open scoped Matrix BigOperators
noncomputable section
local notation "SU2"=>XuGap.ActualSU2HaarU01.SU2
local notation "Mat"=>XuGap.ActualSU2HaarU01.Mat2

def actualOldRHSChargeJMatrix432:Mat:=!![0,1;-1,0]

theorem actualOldRHSChargeJMember432:
    actualOldRHSChargeJMatrix432 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [actualOldRHSChargeJMatrix432,Matrix.mul_apply,Fin.sum_univ_two]
  · norm_num [actualOldRHSChargeJMatrix432,Matrix.det_fin_two]

def actualOldRHSChargeJ432:SU2:=
  Classical.choose (XuGap.ActualSU2HaarU01.mat_surjective_special _
    actualOldRHSChargeJMember432)

theorem actualOldRHSChargeJRead432:
    XuGap.ActualSU2HaarU01.mat actualOldRHSChargeJ432=actualOldRHSChargeJMatrix432:=
  Classical.choose_spec (XuGap.ActualSU2HaarU01.mat_surjective_special _
    actualOldRHSChargeJMember432)

/-- Charge bit is untouched by the inverse coordinate-action
convention since its order is two. Use literal inner map on
actual SU2 rather than independent numerical frame choice. -/
def actualOldRHSNativeCharge432(g:PhysicalSignedTagGroup)(u:SU2):SU2:=
  if g.2=1 then u else actualOldRHSChargeJ432 * u * actualOldRHSChargeJ432⁻¹

end
end Step17Source.Occupied.Marked
