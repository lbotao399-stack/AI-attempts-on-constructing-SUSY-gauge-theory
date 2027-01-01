import Step05ActualFirstMixedHeldKernelScore432

/-! Exact center of the actual first mixed-held score. The only
unpaid receipt is the genuine RAW first exp/log coordinate identity
on the ACTUAL held coordinates. The Core donor is absent from
current tracked main; this theorem does not invent that raw field or
replace it by an arbitrary independent coordinate bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I RR X:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (B:X→ActualFirstHeldPhysicalCoordinates N I RR)
variable (R:ActualFirstMixedHeldLinkReceipt432 A B)

theorem actualFirstMixedHeldZCenter432(z:Used→ℝ)(x0:X)(hBase:B x0=A)
    (hy:0<A.y)
    (hRawLog:∀i:Used,(A.w.loc i.val).1∈R.held→
      actualOldSmallLog432 (A.rawNative z (A.w.loc i.val).1 *
        (A.Ubar (A.w.loc i.val).1)⁻¹) (A.w.loc i.val).2=
      A.w.mean A.rows i.val+(Real.sqrt A.y)⁻¹*z i):
    actualFirstMixedHeldZ432 A B R z x0=z:=by
  funext i
  unfold actualFirstMixedHeldZ432 actualFirstMixedHeldLog432
  by_cases h:(A.w.loc i.val).1∈R.held
  · simp only [h,if_pos,hBase,hRawLog i h,add_sub_cancel_left]
    rw [←mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.2 hy).ne',one_mul]
  · simp [h]

theorem actualFirstMixedHeldCovCenter432(x0:X)(hBase:B x0=A):
    actualFirstMixedHeldCov432 A B x0=(A.w.cov A.rows).submatrix Subtype.val Subtype.val:=by
  simp [actualFirstMixedHeldCov432,hBase]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstMixedHeldZCenter432
