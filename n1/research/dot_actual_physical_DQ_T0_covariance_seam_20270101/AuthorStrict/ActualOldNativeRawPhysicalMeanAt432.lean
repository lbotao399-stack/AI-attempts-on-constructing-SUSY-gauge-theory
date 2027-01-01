import ActualOldNativeRawPhysicalMeanContinuous432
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
variable {X:Type*}[TopologicalSpace X] (t₀:X)
set_option maxHeartbeats 1000000
theorem actualOldNativePhysicalSampleGroupContinuousAt432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(d:ActualFirstVariableOffsetChoice L J)
    (U:X→Config N.val)(zL zR:X→FrameVec I)(hU:ContinuousAt U t₀)(hL:ContinuousAt zL t₀)(hR:ContinuousAt zR t₀):
    ContinuousAt (fun t=>actualOldNativePhysicalSampleGroup432 N (U t) {D with zL:=zL t,zR:=zR t} d) t₀:=by
  let x:=D.member d
  let pL:=actualOrderedLiftRoute D.σL (D.lift x)
  let pR:=actualOrderedLiftRoute D.σR (D.lift x)
  let pM:=List.replicate L (.inl D.axis : Step)
  have heL0:ContinuousAt (fun (t:X)(c:Fin 3)=>-zL t (D.r0,c)) t₀:=continuousAt_pi.mpr (fun c=>((continuous_apply (D.r0,c)).continuousAt.comp hL).neg)
  have heLx:ContinuousAt (fun (t:X)(c:Fin 3)=>zL t (x,c)) t₀:=continuousAt_pi.mpr (fun c=>(continuous_apply (x,c)).continuousAt.comp hL)
  have heR0:ContinuousAt (fun (t:X)(c:Fin 3)=>zR t (D.r0,c)) t₀:=continuousAt_pi.mpr (fun c=>(continuous_apply (D.r0,c)).continuousAt.comp hR)
  have heRx:ContinuousAt (fun (t:X)(c:Fin 3)=>-zR t (x,c)) t₀:=continuousAt_pi.mpr (fun c=>((continuous_apply (x,c)).continuousAt.comp hR).neg)
  have hPL:ContinuousAt (fun t=>signedTransport (U t) D.rootL pL) t₀:=
    (actualOldRawPathContinuousDirect432 D.rootL pL).continuousAt.comp hU
  have hPM:ContinuousAt (fun t=>signedTransport (U t)
      (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d))) pM) t₀:=
    (actualOldRawPathContinuousDirect432 _ _).continuousAt.comp hU
  have hPR:ContinuousAt (fun t=>signedTransport (U t) (endSigned D.rootR pR) (reverseGaugeRoute pR)) t₀:=
    (actualOldRawPathContinuousDirect432 _ _).continuousAt.comp hU
  exact ((((actualOldNativeFrameExpGroupContinuous432.continuousAt.comp heL0).mul
    (actualOldNativeFrameExpGroupContinuous432.continuousAt.comp heLx)).mul hPL).mul hPM).mul
    ((hPR.mul (actualOldNativeFrameExpGroupContinuous432.continuousAt.comp heRx)).mul
      (actualOldNativeFrameExpGroupContinuous432.continuousAt.comp heR0))

theorem actualOldNativePhysicalQuaternionAverageContinuousAt432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:X→Config N.val)(zL zR:X→FrameVec I)(hU:ContinuousAt U t₀)(hL:ContinuousAt zL t₀)(hR:ContinuousAt zR t₀):
    ContinuousAt (fun t=>actualOldNativePhysicalQuaternionAverage432 N (U t) {D with zL:=zL t,zR:=zR t}) t₀:=by
  unfold actualOldNativePhysicalQuaternionAverage432
  apply tendsto_finsetSum
  intro d _
  exact (continuousAt_const : ContinuousAt (fun _ : X => (1/(L:ℝ)^(4*J))) t₀).smul (actualOldRawQvecContinuous432.continuousAt.comp
    (actualOldNativePhysicalSampleGroupContinuousAt432 N t₀ D d U zL zR hU hL hR))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalQuaternionAverageContinuousAt432
