import ActualOldNativeFirstW1CommonPureGaugeCap432
import ActualOldNativeFirstW1SmoothPurePointPrice432
import ActualOldNativeFirstW1CorrectorFullRow432
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1400000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
attribute [local instance] Classical.propDecidable
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem coarsePureReadCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(e:Link m)
 (hWeak:chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ):
 chord ((R.pair U).Ustar e*(gaugeFrame g (fun _=>1) e)⁻¹)≤δ:=by
 let A:=gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar
 have h:gaugeFrame g A=(R.pair U).Ustar:=by
   dsimp [A]
   rw [actualOldNativeCommonGaugeCompose432]
   funext l
   simp [gaugeFrame]
 rw [←h,actualOldNativeCommonGaugeRelativeChord432]
 simpa [A] using hWeak
theorem coarsePurePathAdjointCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(x:Site m)(p:List Step)
 (hWeak:∀e∈actualRouteReads x p,chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (c e:Fin 3):
 ‖actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Ustar x p) c e-
   actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame g (fun _=>1)) x p) c e‖≤
       2*δ*(p.length:ℝ):=
 actualOldNativeLocalRouteAdjointDifference432 _ _ _ _ _
    (fun e he=>R.coarsePureReadCap432 U g δ e (hWeak e he)) c e
theorem rawColumnCorrectorPureOnePrice432{Read:Type}
 (U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(ζ:ℂ)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)
 (i j:ActualOldNativeSpinCompression432 n m)(d:LiftVector)
 (hWeak:∀e∈actualRouteReads (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i)
      (canonicalRoute (actualOldNativeCompressionLift432 R.L R.hL i j d)),crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (c e:Fin 3):
 let A:=actualOldNativeCompressionCorrector432 1 R.L (by decide) R.hL R.hNM ζ (R.pair U).Vcolumn cut readF a
 let Q:=actualOldNativeCompressionCorrector432 1 R.L (by decide) R.hL R.hNM ζ (R.pureRawReference432 U g) cut readF a
 let F:=‖actualOldNativeCellResolventFourier432 1 R.L (by decide) R.hL ζ d
      (actualOldNativeCompressionCellIndex432 R.L R.hL i) (actualOldNativeCompressionCellIndex432 R.L R.hL j)‖
 let l:ℝ:=(canonicalRoute (actualOldNativeCompressionLift432 R.L R.hL i j d)).length
 ‖A.coeff i j d c e-Q.coeff i j d c e‖*A.weight i j d≤
 if actualOldNativeFirstCorrectorHit432 R.L R.hL R.hNM i j d then
   F*2*(2*R.d0+δ)*l*Real.exp (a*l) else 0:=by
 classical
 let x:=actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i
 let route:=canonicalRoute (actualOldNativeCompressionLift432 R.L R.hL i j d)
 dsimp only [actualOldNativeCompressionCorrector432,actualOldNativeFirstCorrectorHit432]
 by_cases h:endSigned x route=actualOldNativeCompressionFineSite432 R.L R.hL R.hNM j
 · rw [if_pos h,if_pos h,if_pos h]
   change ‖(actualOldNativeCellResolventFourier432 1 R.L (by decide) R.hL ζ d
      (actualOldNativeCompressionCellIndex432 R.L R.hL i) (actualOldNativeCompressionCellIndex432 R.L R.hL j)*
      actualOldNativeCutReadPhase432 cut (actualRouteReads x route))*
      actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Vcolumn x route) c e-
      (actualOldNativeCellResolventFourier432 1 R.L (by decide) R.hL ζ d
      (actualOldNativeCompressionCellIndex432 R.L R.hL i) (actualOldNativeCompressionCellIndex432 R.L R.hL j)*
      actualOldNativeCutReadPhase432 cut (actualRouteReads x route))*
      actualOldNativeAdjointBlock432 (signedTransport (R.pureRawReference432 U g) x route) c e‖*
       Real.exp (a*route.length)≤_
   rw [←mul_sub,norm_mul,norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
   have hP:=R.rawColumnPurePathAdjointCap432 U g δ hδ hd hχ x route hWeak c e
   calc
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (Real.exp_pos _).le
    _=_:=by ring
 · rw [if_neg h,if_neg h,if_neg h]
   simp
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.coarsePurePathAdjointCap432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.rawColumnCorrectorPureOnePrice432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaPlaquette851
 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
theorem actualOldNativeCommonCanonicalSameNetEnd432(x:Site n)(p:List Step)(d:LiftVector)
 (h:∀i,signedNet p i=d i):endSigned x (canonicalRoute d)=endSigned x p:=by
 apply siteCoordInjective
 intro i
 change actualOldNativeCoord432 (endSigned x (canonicalRoute d)) i=
   actualOldNativeCoord432 (endSigned x p) i
 rw [actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432,canonicalRoute_net,h]
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
def pureCompressionFrame432(U:Config n)(g:Site m→SU2)(i:ActualOldNativeSpinCompression432 n m):SU2:=
 match i with
 | .inl f=>R.pureRawFrame432 U g f.val.1
 | .inr k=>g k.val.1
theorem pureCompressionFrameFineSite432(U:Config n)(g:Site m→SU2)(i:ActualOldNativeSpinCompression432 n m):
 R.pureRawFrame432 U g (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i)=R.pureCompressionFrame432 U g i:=by
 cases i with
 | inl f=>rfl
 | inr k=>exact R.pureRawFrameCenter432 U g k.val.1
theorem pureCompressionPathEndpoint432(U:Config n)(g:Site m→SU2)
 (i j:ActualOldNativeSpinCompression432 n m)(p:List Step)
 (h:endSigned (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i) p=
    actualOldNativeCompressionFineSite432 R.L R.hL R.hNM j):
 signedTransport (R.pureRawReference432 U g) (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i) p=
 R.pureCompressionFrame432 U g i*(R.pureCompressionFrame432 U g j)⁻¹:=by
 rw [R.pureRawReferenceTransport432 U g,h,R.pureCompressionFrameFineSite432 U g i,
   R.pureCompressionFrameFineSite432 U g j]
theorem pureCorrectorPathEndpoint432(U:Config n)(g:Site m→SU2)
 (i j:ActualOldNativeSpinCompression432 n m)(d:LiftVector)
 (h:actualOldNativeFirstCorrectorHit432 R.L R.hL R.hNM i j d):
 signedTransport (R.pureRawReference432 U g) (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i)
      (canonicalRoute (actualOldNativeCompressionLift432 R.L R.hL i j d))=
 R.pureCompressionFrame432 U g i*(R.pureCompressionFrame432 U g j)⁻¹:=
 R.pureCompressionPathEndpoint432 U g i j _ h
theorem pureCanonicalPathEndpoint432(U:Config n)(g:Site m→SU2)
 (i j:ActualOldNativeSpinCompression432 n m)(p:List Step)(d:LiftVector)
 (h:endSigned (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i) p=
    actualOldNativeCompressionFineSite432 R.L R.hL R.hNM j)
 (hNet:∀k,signedNet p k=d k):
 signedTransport (R.pureRawReference432 U g) (actualOldNativeCompressionFineSite432 R.L R.hL R.hNM i)
      (canonicalRoute d)=R.pureCompressionFrame432 U g i*(R.pureCompressionFrame432 U g j)⁻¹:=by
 apply R.pureCompressionPathEndpoint432 U g i j
 rw [actualOldNativeCommonCanonicalSameNetEnd432 _ p d hNet,h]
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pureCorrectorPathEndpoint432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pureCanonicalPathEndpoint432
