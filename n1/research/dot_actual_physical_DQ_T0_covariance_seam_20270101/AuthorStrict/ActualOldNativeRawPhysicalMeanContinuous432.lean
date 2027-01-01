import ActualOldNativeRawPhysicalUniformMean432
import ActualOldNativePhysicalInputInsertionContinuous432
import ActualOldNativeRawSameLawBorelBondCore432
import ActualOldNativeRawSameLawBorelFrameDirect432
/-! Actual normalized connector's underlying finite quaternion
sample average is continuous in the true group-valued physical
field and same endpoint frame coordinates on fixed geometry. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeQuaternionChord851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
variable {X:Type*}[TopologicalSpace X]
theorem actualOldNativePhysicalSampleGroupContinuous432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J)
    (U:X→Config N.val)(zL zR:X→FrameVec I)(hU:Continuous U)(hL:Continuous zL)(hR:Continuous zR):
    Continuous (fun t=>actualOldNativePhysicalSampleGroup432 N (U t) {D with zL:=zL t,zR:=zR t} d):=by
  let x:=D.member d
  let pL:=actualOrderedLiftRoute D.σL (D.lift x)
  let pR:=actualOrderedLiftRoute D.σR (D.lift x)
  let pM:=List.replicate L (.inl D.axis : Step)
  have heL0:Continuous (fun (t:X)(c:Fin 3)=>-zL t (D.r0,c)):=continuous_pi (fun c=>((continuous_apply (D.r0,c)).comp hL).neg)
  have heLx:Continuous (fun (t:X)(c:Fin 3)=>zL t (x,c)):=continuous_pi (fun c=>(continuous_apply (x,c)).comp hL)
  have heR0:Continuous (fun (t:X)(c:Fin 3)=>zR t (D.r0,c)):=continuous_pi (fun c=>(continuous_apply (D.r0,c)).comp hR)
  have heRx:Continuous (fun (t:X)(c:Fin 3)=>-zR t (x,c)):=continuous_pi (fun c=>((continuous_apply (x,c)).comp hR).neg)
  have hPL:Continuous (fun t=>signedTransport (U t) D.rootL pL):=
    (actualOldRawPathContinuousDirect432 D.rootL pL).comp hU
  have hPM:Continuous (fun t=>signedTransport (U t)
      (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) pM):=
    (actualOldRawPathContinuousDirect432 _ _).comp hU
  have hPR:Continuous (fun t=>signedTransport (U t) (endSigned D.rootR pR) (reverseGaugeRoute pR)):=
    (actualOldRawPathContinuousDirect432 _ _).comp hU
  exact ((((actualOldNativeFrameExpGroupContinuous432.comp heL0).mul
    (actualOldNativeFrameExpGroupContinuous432.comp heLx)).mul hPL).mul hPM).mul
    ((hPR.mul (actualOldNativeFrameExpGroupContinuous432.comp heRx)).mul
      (actualOldNativeFrameExpGroupContinuous432.comp heR0))

theorem actualOldNativePhysicalQuaternionAverageContinuous432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:X→Config N.val)(zL zR:X→FrameVec I)(hU:Continuous U)(hL:Continuous zL)(hR:Continuous zR):
    Continuous (fun t=>actualOldNativePhysicalQuaternionAverage432 N (U t) {D with zL:=zL t,zR:=zR t}):=by
  unfold actualOldNativePhysicalQuaternionAverage432
  apply continuous_finset_sum
  intro d _
  exact (continuous_const : Continuous (fun _ : X => (1/(L:ℝ)^(4*J)))).smul (actualOldRawQvecContinuous432.comp
    (actualOldNativePhysicalSampleGroupContinuous432 N D d U zL zR hU hL hR))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalQuaternionAverageContinuous432
