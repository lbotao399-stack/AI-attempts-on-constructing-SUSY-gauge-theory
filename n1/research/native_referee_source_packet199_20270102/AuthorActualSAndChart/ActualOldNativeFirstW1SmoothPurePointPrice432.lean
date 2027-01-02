import ActualOldNativeSmoothColumnFullPrice432
import ActualOldNativeFirstW1CommonPureGaugeCap432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairedGaugeFrame851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativePureGaugePath432(g:Site n→SU2)(x:Site n)(p:List Step):
 signedTransport (gaugeFrame g (fun _=>1)) x p=g x*(g (endSigned x p))⁻¹:=by
 induction p generalizing x with
 | nil=>simp [signedTransport,endSigned]
 | cons s p ih=>
   simp only [signedTransport,endSigned,ih]
   cases s with
   | inl j=>simp [stepUnit,stepEnd,gaugeFrame] <;> group
   | inr j=>simp [stepUnit,stepEnd,gaugeFrame,advance_retreat] <;> group
namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem pureRawReferenceTransport432(U:Config n)(g:Site m→SU2)(x:Site n)(p:List Step):
 signedTransport (R.pureRawReference432 U g) x p=
 R.pureRawFrame432 U g x*(R.pureRawFrame432 U g (endSigned x p))⁻¹:=
 actualOldNativePureGaugePath432 _ _ _
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pureRawReferenceTransport432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem pureRawFrameCenter432(U:Config n)(g:Site m→SU2)(y:Site m):
 R.pureRawFrame432 U g (fineCenter R.L R.hL R.hNM y)=g y:=by
 unfold pureRawFrame432
 rw [R.commonRawUndoRoot432 U y,fineCenterParent,one_mul]
theorem pureRawSmoothEndpoint432(U:Config n)(g:Site m→SU2)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 R.L)
 (h:endSigned x.1 (actualOldNativeSmoothPathRoute432 R.L p)=fineCenter R.L R.hL R.hNM y.1):
 signedTransport (R.pureRawReference432 U g) x.1 (actualOldNativeSmoothPathRoute432 R.L p)=
 R.pureRawFrame432 U g x.1*(g y.1)⁻¹:=by
 rw [R.pureRawReferenceTransport432 U g,h,R.pureRawFrameCenter432 U g]
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pureRawSmoothEndpoint432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
attribute [local instance] Classical.propDecidable
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem rawColumnSmoothPureOnePrice432{Read:Type}
 (U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeSmoothPathChoice432 R.L)
 (hWeak:∀e∈actualRouteReads x.1 (actualOldNativeSmoothPathRoute432 R.L p),crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (c e:Fin 3):
 let S:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pair U).Vcolumn cut readF a
 let Q:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pureRawReference432 U g) cut readF a
 ‖S.coeff x y p c e-Q.coeff x y p c e‖*S.weight x y p≤
 if actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM x y p then
   ((R.L:ℝ)*Real.sqrt R.L)/((R.L:ℝ)^16*24)*
     (32*(2*R.d0+δ)*(R.L:ℝ))*Real.exp (a*(16*R.L)) else 0:=by
 classical
 let route:=actualOldNativeSmoothPathRoute432 R.L p
 have hl:route.length≤16*R.L:=actualOldNativeSmoothRouteLength432 R.L p
 have hl':(route.length:ℝ)≤16*(R.L:ℝ):=by exact_mod_cast hl
 dsimp only [actualOldNativeSmoothColorColumn432,actualOldNativeSmoothColumnHit432]
 by_cases h:endSigned x.1 route=fineCenter R.L R.hL R.hNM y.1 ∧ x.2=y.2
 · rw [if_pos h,if_pos h,if_pos h]
   change ‖(actualOldNativeSmoothColumnScalar432 R.L*actualOldNativeCutReadPhase432 cut
      (actualRouteReads x.1 route))*actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Vcolumn x.1 route) c e-
      (actualOldNativeSmoothColumnScalar432 R.L*actualOldNativeCutReadPhase432 cut
      (actualRouteReads x.1 route))*actualOldNativeAdjointBlock432 (signedTransport (R.pureRawReference432 U g) x.1 route) c e‖*
      Real.exp (a*route.length)≤_
   rw [←mul_sub,norm_mul,norm_mul,actualOldNativeSmoothColumnScalarNorm432,actualOldNativeCorrectorAPNorm432,mul_one]
   apply mul_le_mul
   · apply mul_le_mul_of_nonneg_left _ (by positivity)
     refine (R.rawColumnPurePathAdjointCap432 U g δ hδ hd hχ x.1 route hWeak c e).trans ?_
     nlinarith [mul_le_mul_of_nonneg_left hl' (show 0≤2*(2*R.d0+δ) by positivity)]
   · apply Real.exp_le_exp.mpr
     exact mul_le_mul_of_nonneg_left hl' ha
   · positivity
   · positivity
 · rw [if_neg h,if_neg h,if_neg h]
   simp
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.rawColumnSmoothPureOnePrice432
