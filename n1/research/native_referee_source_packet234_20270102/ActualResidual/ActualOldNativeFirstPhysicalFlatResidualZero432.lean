import ActualFirstNativePhysicalResolventKTRead432
import ActualOldNativeDirectSmoothCorrectorCommonJet432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

/-- At zero wave the literal actual physical residual of the same
flat field is identically zero at each original occurrence. The
original shape at a common source is identity by its actual chain law,
not by imposing an independent flat label equivalence. -/
theorem actualOldNativeFirstPhysicalFlatResidualZero432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(readX readF:Link n→List Read)(readC:Link m→List Read)(ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (r:(actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC
      (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ).Path i j):
    (actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a readX readF readC
      (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ).coeff i j r=0:=by
  let A:=actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a readX readF readC
      (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
  let h:=actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a readX readF readC
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) 0 0 ζ ζ
  change A.Path i j at r
  have he:h.shape i j (h.shape i j r)=h.shape i j r:=
    actualOldNativeFirstPhysicalProductShapeComp432 L hL hn cutF cutC η K a readX readF readC
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
      (fun _=>1) (fun _=>1) (fun _=>1) 0 0 0 ζ ζ ζ i j r
  have hid:h.shape i j r=r:=(h.shape i j).injective he
  change A.coeff i j (h.shape i j r)*actualOldNativeAdjointBlock432
    (signedTransport (fun _=>1) (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (A.lift i j r)))-A.coeff i j r=0
  rw [hid,actualOldNativeIdentityTransport432,show actualOldNativeAdjointBlock432 (1:SU2)=1 from adjoint_one,mul_one,sub_self]
#print axioms actualOldNativeFirstPhysicalFlatResidualZero432
end
end Step17Source.Occupied.Marked
