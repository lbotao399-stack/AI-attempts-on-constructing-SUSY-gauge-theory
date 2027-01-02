import Step05ActualNativeAffineProtectedRecord432
import ActualOldFlatProtectedMeanTangent432

/-! Actual original flat measured protected Q derivative, not an
independent affine predictor. The retained actual local affine read
hypotheses apply to the same A and both physical endpoint patches. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators
noncomputable section
variable (N:ℕ+){I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualAffineProtectedMeasuredDQ432(hL:0<L)(hodd:L%2=1)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(hzL:D.zL=0)(hzR:D.zR=0)
    (A:ActualFrameInput N.val)(col:Fin 3)
    (b:Fin 4→Fin 4→ℝ)(hdiag:∀j,b j j=0)(hskew:∀i j,b i j= -b j i)
    (c:ℝ)(t:LiftVector)
    (hMean:∀j,∑u:I,(D.lift u j:ℝ)=0)
    (hRoot:D.rootL=rawTopNativePeriodizeLiftSite432 (n:=N.val) t)
    (hReadL:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432 (t+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      A ((rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1,col)=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadR:∀x u o,∀d∈rawTopNativeLiftedPathDescriptors432
      ((t+(fun j=>if D.axis=j then (L:ℤ) else 0))+D.lift x) (actualOrderedLiftRoute o (D.lift u-D.lift x)),
      A ((rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1,col)=firstLiftedAffine432 b c d.1.1 d.1.2)
    (hReadS:∀q:ActualFirstVariableOffsetChoice L J,∀d∈rawTopNativeLiftedPathDescriptors432
      (t+D.lift (D.member q)) (List.replicate L (.inl D.axis)),
      A ((rawTopNativePeriodizeLiftDescriptor432 (n:=N.val) d).1,col)=firstLiftedAffine432 b c d.1.1 d.1.2):
    colorCoeff (deriv (actualOldDirectProtectedGerm432 N (fun _=>1) D A) 0) col=
      (L:ℝ)*firstLiftedAffine432 b c t D.axis:=by
  rw [actualOldDirectProtectedFlatRootedDQ432 N hL D hzL hzR]
  exact actualAffineProtectedRecordLinear432 hL hodd D (fun e=>A (e,col))
    b hdiag hskew c t hMean hRoot hReadL hReadR hReadS

theorem actualAffineScaledCoarseStart432 (b:Fin 4→Fin 4→ℝ)(L:ℕ)(hL:0<L)
    (y:LiftVector)(i:Fin 4):
    (L:ℝ)*firstLiftedAffine432 b (1/(L:ℝ)^2) (fun j=>(L:ℤ)*y j) i=
      firstLiftedAffine432 b 1 y i:=by
  have h:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  unfold firstLiftedAffine432
  push_cast
  have he:(∑j:Fin 4,((L:ℝ)*(y j:ℝ))*b j i)=
      (L:ℝ)*(∑j:Fin 4,(y j:ℝ)*b j i):=by simp [Finset.mul_sum,mul_assoc]
  rw [he]
  field_simp [h] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineProtectedMeasuredDQ432
#print axioms Step17Source.Occupied.Marked.actualAffineScaledCoarseStart432
