import ActualPortNativePiTurnPayA432
import ActualPortTargetShapeLocalMatrix432
/-! Actual proper pi-turn AP factor commutes with true reflected
partner site. Original payA=+1 (two winds), time endpoint seam
factors swap and all non-time coordinates agree. No arbitrary sign. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}
theorem actualPortNativePiTurnMirrorFactor432(d x:Site N):
    actualPortShapeLocalFactor432 (actualPortNativeMirrorTurn432 (0:Cover)) d (YM.CF.Fixed.partnerSite N 3 x)=
      actualPortShapeLocalFactor432 (actualPortNativeMirrorTurn432 (0:Cover)) d x:=by
  unfold actualPortShapeLocalFactor432
  rw [actualPortNativePiTurnPayA432,actualPortNativePiTurnPayA432,mul_one,mul_one]
  change actualPortSeamSiteSign432 d (YM.CF.Fixed.partnerSite N 3 x)*
      actualPortSeamSiteSign432 d ((actualPortNativeMirrorTurn432 (0:Cover)).mills N (YM.CF.Fixed.partnerSite N 3 x))=
    actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d ((actualPortNativeMirrorTurn432 (0:Cover)).mills N x)
  rw [actualPortNativePiTurnMirrorCommute432]
  unfold actualPortSeamSiteSign432
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [actualPortTargetMirrorMatter432,actualPortTargetMirrorMatter432]
  by_cases ht:i=3
  · subst i
    simp only [Function.update_self]
    have hm:((actualPortNativeMirrorTurn432 (0:Cover)).mills N x) 3=-1-x 3:=by
      rw [actualPortNativePiTurnSite432]
      simp
    rw [hm]
    have hx:(-1-(-1-x 3):ZMod N.val)=x 3:=by abel
    rw [hx,mul_comm]
  · simp [Function.update_of_ne ht,ht]
end
end Paper
#print axioms Paper.actualPortNativePiTurnMirrorFactor432
