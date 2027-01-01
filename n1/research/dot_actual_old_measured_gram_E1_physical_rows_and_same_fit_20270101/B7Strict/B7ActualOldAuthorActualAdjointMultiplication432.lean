import B7ActualOldAuthorActualColorIntertwiner432

/-! Actual old color representation multiplicativity derived from the
literal patched author intertwiner, not assumed for component products. -/
noncomputable section
open Matrix Complex
open scoped Matrix
namespace B7ActualOldAuthorColor

theorem oldAdj_eq (u : Old) :
    oldAdj u=C*YM.CF.SU.each
      (XuGap.ActualFiniteSU2OverlapU01.fundamental u)*star C := by
  have h := congrArg (fun M=>M*star C) (actual_color_intertwiner u)
  rw [mul_assoc (oldAdj u),C_unitary_right,mul_one,
    B7ActualOldAuthorPhysicalGroup.fundamental] at h
  exact h

theorem oldAdj_mul (u v:Old) :
    oldAdj (u*v)=oldAdj u*oldAdj v := by
  rw [oldAdj_eq,oldAdj_eq u,oldAdj_eq v]
  change C*YM.CF.SU.each
      (XuGap.ActualFiniteSU2OverlapU01.fundamental u*
       XuGap.ActualFiniteSU2OverlapU01.fundamental v)*star C = _
  rw [YM.CF.SU.each_mul]
  simp [mul_assoc,←mul_assoc (star C) C,C_unitary_left]

end B7ActualOldAuthorColor
