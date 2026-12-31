import ActualFlagshipColorBracketDotZero432
import ActualFlagshipBareP3RowDirectional432

/-! Mixed physical covariance of a full signed curvature or
transported ell row, expressed on the actual positive row type.
The soft group residual is invariant, so its mixed covariance
target is exactly zero. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFlagshipBareMixedCovarianceRow432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(u:ActualJointGaugeSite432 N→ℝ):
    ActualJointPositiveRow432 N M→ℝ:=
  let E:=actualFlagshipBareJointPositiveRow432 gaugeHs step row data cutF read v
  let center:Paper.Lattice N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  fun r=>match r with
  | .inl (h,.inl p)=>actualOrdinaryColorBracket
      (fun c=>u (actualOrdinarySignedSite center h p.1,c))
      (fun c=>E (.inl (h,.inl (p.1,p.2.1,c)))) p.2.2
  | .inl (h,.inr p)=>actualOrdinaryColorBracket
      (fun c=>u (actualOrdinarySignedSite center h p.1,c))
      (fun c=>E (.inl (h,.inr (p.1,p.2.1,c)))) p.2.2
  | .inr _=>0

theorem actualFlagshipBareMixedCovarianceDotZero432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(read:ActualOrdinaryJointPatchRead432 step data cutF)
    (v:ActualJointTangent432 N M→ℝ)(B:FirstStationaryPotential M)
    (u:ActualJointGaugeSite432 N→ℝ):
    (∑ r:ActualJointPositiveRow432 N M,
      (actualFlagshipBareJointPositiveRow432 gaugeHs step row data cutF read v r-
        actualFlagshipBarePhysicalNoiseLoad432 step B r)*
      actualFlagshipBareMixedCovarianceRow432 gaugeHs step row data cutF read v u r)=0:=by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  simp only [actualFlagshipBareMixedCovarianceRow432,actualFlagshipBarePhysicalNoiseLoad432,
    sub_zero,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_eq_zero
  intro h _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [actualFlagshipColorBracketDotZero432,Finset.sum_const_zero,zero_add]

end Step17Source.Occupied.Marked
