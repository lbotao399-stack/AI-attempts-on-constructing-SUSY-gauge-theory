import YM.CF.Matter.Rep
import Mathlib.LinearAlgebra.UnitaryGroup
/-! The actual port's SU(2) group is precisely the defining matrix SU(2)
used by Paper.SU2. The target uses this same literal abbreviated type. -/
namespace Paper
open Matrix
noncomputable section
set_option maxHeartbeats 150000
abbrev TargetMatrixSU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
def actualPortSU2MatrixEquiv432 : YM.CF.SU.E ≃* TargetMatrixSU2 where
  toFun u := ⟨u.val.val,mem_specialUnitaryGroup_iff.mpr ⟨u.val.property,u.property⟩⟩
  invFun u := ⟨⟨u.val,(mem_specialUnitaryGroup_iff.mp u.property).1⟩,(mem_specialUnitaryGroup_iff.mp u.property).2⟩
  left_inv u := Subtype.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext rfl
  map_mul' u v := Subtype.ext rfl
@[simp] theorem actualPortSU2MatrixValue432 (u:YM.CF.SU.E):
    (actualPortSU2MatrixEquiv432 u).val=YM.CF.SU.fund u:=rfl
end
end Paper
#print axioms Paper.actualPortSU2MatrixValue432
