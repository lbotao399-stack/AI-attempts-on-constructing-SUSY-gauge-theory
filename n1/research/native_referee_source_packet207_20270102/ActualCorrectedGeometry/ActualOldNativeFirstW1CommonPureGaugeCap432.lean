import ActualOldNativeScheduledPairBorel432
import ActualOldNativeGroupedBandPaths432
import OriginalActualRepairPathCompatibility851
import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
 XuGap.ActualNativeAdjointPathLipschitz851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCommonGaugeRelativeChord432 (g:Site n→SU2)(A B:Config n)(e:Link n):
 chord (gaugeFrame g A e*(gaugeFrame g B e)⁻¹)=chord (A e*(B e)⁻¹):=by
 have he:gaugeFrame g A e*(gaugeFrame g B e)⁻¹=g e.1*(A e*(B e)⁻¹)*(g e.1)⁻¹:=by unfold gaugeFrame;group
 rw [he,chordConj]
theorem actualOldNativeCommonClipRelative432 (g:Site n→SU2)(A B:Config n)(d0:ℝ)(hd:0≤d0)
 (χ:ℝ→ℝ)(hχ:∀s,0≤χ s∧χ s≤1)(e:Link n):
 chord (gaugeFrame g (clippedField A B d0 χ) e*(gaugeFrame g B e)⁻¹)≤2*d0:=by
 rw [actualOldNativeCommonGaugeRelativeChord432]
 unfold clippedField
 rw [mul_assoc,mul_inv_cancel,mul_one]
 exact compactClipCap _ _ hd _ hχ
namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
def commonRawReference432(U:Config n):Config n:=
 gaugeFrame (actualOldNativeAuxiliaryUndoFrame432 U (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag))
   (centeredReplica R.L (R.pair U).Ustar)
theorem commonRawReferenceVcolumnCap432(U:Config n)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(e:Link n):
 chord ((R.pair U).Vcolumn e*(R.commonRawReference432 U e)⁻¹)≤2*R.d0:=by
 let F:=actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag
 let g:=actualOldNativeAuxiliaryUndoFrame432 U F
 let W:Config m:=(R.pair U).Ustar
 change chord (gaugeFrame g (clippedField (gaugeFrame (fun x=>(g x)⁻¹) U)
   (centeredReplica R.L W) R.d0 R.χ) e*(gaugeFrame g (centeredReplica R.L W) e)⁻¹)≤_
 exact actualOldNativeCommonClipRelative432 _ _ _ _ hd _ hχ e
theorem commonRawReferenceVfCap432(U:Config n)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(e:Link n):
 chord ((R.pair U).Vf e*(R.commonRawReference432 U e)⁻¹)≤2*R.d0:=by
 let F:=actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag
 let g:=actualOldNativeAuxiliaryUndoFrame432 U F
 let Vs:Config n:=(R.pair U).Vstar
 let gs:=actualOldNativeAuxiliaryUndoFrame432 Vs F
 let W:Config m:=(R.pair U).Ustar
 change chord (gaugeFrame g (clippedField (gaugeFrame (fun x=>(gs x)⁻¹) Vs)
   (centeredReplica R.L W) R.d0 R.χ) e*(gaugeFrame g (centeredReplica R.L W) e)⁻¹)≤_
 exact actualOldNativeCommonClipRelative432 _ _ _ _ hd _ hχ e
theorem commonRawUndoRoot432(U:Config n)(y:Site m):
 actualOldNativeAuxiliaryUndoFrame432 U (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag)
   (fineCenter R.L R.hL R.hNM y)=1:=by
 let F:=actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag
 have hr:F.root (fineCenter R.L R.hL R.hNM y)=fineCenter R.L R.hL R.hNM y:=
   actualOldNativeAuxiliaryForestRoots432 R.L R.hL R.hNM R.tag y
 have hP:=F.rootPath _ hr
 unfold actualOldNativeAuxiliaryUndoFrame432
 change (signedTransport U (F.root (fineCenter R.L R.hL R.hNM y)) (F.route (fineCenter R.L R.hL R.hNM y)))⁻¹=1
 rw [hP]
 simp [signedTransport]
end ActualOldNativeAlignedScheduledRepair432
theorem actualOldNativeLocalRouteRelativeChord432(U V:Config n)(x:Site n)(p:List Step)(δ:ℝ)
 (h:∀e∈actualRouteReads x p,chord (U e*(V e)⁻¹)≤δ):
 chord (signedTransport U x p*(signedTransport V x p)⁻¹)≤(p.length:ℝ)*δ:=by
 induction p generalizing x with
 | nil=>
   simp only [signedTransport,inv_one,mul_one,List.length_nil,Nat.cast_zero,zero_mul]
   unfold chord traceReal
   rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
   norm_num [Matrix.trace,Fin.sum_univ_two]
 | cons s p ih=>
   have hs:chord (stepUnit U x s*(stepUnit V x s)⁻¹)≤δ:=by
     have he:=h (stepStoredLink x s) (by simp [actualRouteReads])
     cases s
     · exact he
     · simpa only [stepUnit,stepStoredLink,relativeChordInv] using he
   have hp:=ih (stepEnd x s) (fun e he=>h e (by simp [actualRouteReads,he]))
   simp only [signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
   exact (relativeChordMul _ _ _ _).trans (by linarith)
theorem actualOldNativeLocalRouteAdjointDifference432(U V:Config n)(x:Site n)(p:List Step)(δ:ℝ)
 (h:∀e∈actualRouteReads x p,chord (U e*(V e)⁻¹)≤δ)(c e:Fin 3):
 ‖actualOldNativeAdjointBlock432 (signedTransport U x p) c e-
   actualOldNativeAdjointBlock432 (signedTransport V x p) c e‖≤2*δ*(p.length:ℝ):=by
 have h1:=actualAdjointEntryChord (signedTransport U x p) (signedTransport V x p) c e
 have h2:=actualOldNativeLocalRouteRelativeChord432 U V x p δ h
 change ‖XuGap.ActualU1AdjointAlgebraU01.adMatrix (signedTransport U x p) c e-
   XuGap.ActualU1AdjointAlgebraU01.adMatrix (signedTransport V x p) c e‖≤_
 linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.commonRawReferenceVcolumnCap432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.commonRawReferenceVfCap432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.commonRawUndoRoot432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalRouteAdjointDifference432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairCompactAngle851 XuGap.ActualRepairClippedField851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairPathCompatibility851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCommonPhysicalParentAdvance432 (L:ℕ)(hn:n=L*m)(x:Site n)(j:Fin 4):
    physicalParent (m:=m) L (advance x j)=
      if crosses L x j then advance (physicalParent (m:=m) L x) j
      else physicalParent (m:=m) L x:=by
  classical
  apply siteCoordInjective
  intro i
  have hp:=parentAdvance (m:=m) L hn x j i
  unfold physicalParent
  rw [fromNativeSiteCoord,hp]
  by_cases h:crosses L x j
  · simp only [h,if_true,and_true,coordAdvance]
    by_cases he:j=i
    · simp [he,fromNativeSiteCoord,Fin.val_add,ZMod.natCast_mod]
    · simp [he,fromNativeSiteCoord]
  · simp [h,fromNativeSiteCoord]
theorem actualOldNativeCommonReplicaGauge432(L:ℕ)(hNM:n=L*m)(V:Config m)(g:Site m→SU2):
 centeredReplica (n:=n) L (gaugeFrame g V)=
 gaugeFrame (fun x=>g (physicalParent (m:=m) L x)) (centeredReplica (n:=n) L V):=by
 funext e
 unfold gaugeFrame centeredReplica
 dsimp only
 rw [actualOldNativeCommonPhysicalParentAdvance432 L hNM]
 by_cases h:crosses L e.1 e.2
 · simp [h]
 · simp [h]
theorem actualOldNativeCommonGaugeCompose432(g h:Site n→SU2)(V:Config n):
 gaugeFrame g (gaugeFrame h V)=gaugeFrame (fun x=>g x*h x) V:=by
 funext e
 unfold gaugeFrame
 group
namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
def pureRawFrame432(U:Config n)(g:Site m→SU2)(x:Site n):SU2:=
 actualOldNativeAuxiliaryUndoFrame432 U (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag) x*
   g (physicalParent (m:=m) R.L x)
def pureRawReference432(U:Config n)(g:Site m→SU2):Config n:=gaugeFrame (R.pureRawFrame432 U g) (fun _=>1)
theorem commonRawReferenceGaugeExact432(U:Config n)(g:Site m→SU2):
 R.commonRawReference432 U=
 gaugeFrame (R.pureRawFrame432 U g)
  (centeredReplica (n:=n) R.L (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar)):=by
 let F:=actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag
 let raw:=actualOldNativeAuxiliaryUndoFrame432 U F
 let liftg:=fun x:Site n=>g (physicalParent (m:=m) R.L x)
 unfold commonRawReference432
 rw [actualOldNativeCommonReplicaGauge432 R.L R.hNM]
 rw [actualOldNativeCommonGaugeCompose432]
 have h:(fun x:Site n=>R.pureRawFrame432 U g x*
      (g (physicalParent (m:=m) R.L x))⁻¹)=raw:=by
   funext x
   change (raw x*liftg x)*(liftg x)⁻¹=raw x
   group
 rw [h]
theorem commonRawReferencePureCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(e:Link n)
 (hWeak:crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ):
 chord (R.commonRawReference432 U e*(R.pureRawReference432 U g e)⁻¹)≤δ:=by
 rw [R.commonRawReferenceGaugeExact432 U g]
 unfold pureRawReference432
 rw [actualOldNativeCommonGaugeRelativeChord432]
 simp only [inv_one,mul_one]
 unfold centeredReplica
 by_cases h:crosses R.L e.1 e.2
 · simp only [h,if_true]
   exact hWeak h
 · rw [if_neg h]
   have he:chord (1:SU2)=0:=by
     unfold chord traceReal
     rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
     norm_num [Matrix.trace,Fin.sum_univ_two]
   rw [he]
   exact hδ
theorem rawColumnPureReadCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(e:Link n)
 (hWeak:crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ):
 chord ((R.pair U).Vcolumn e*(R.pureRawReference432 U g e)⁻¹)≤2*R.d0+δ:=by
 have hA:=R.commonRawReferenceVcolumnCap432 U hd hχ e
 have hB:=R.commonRawReferencePureCap432 U g δ hδ e hWeak
 let A:=(R.pair U).Vcolumn e
 let B:=R.commonRawReference432 U e
 let C:=R.pureRawReference432 U g e
 have h:=nativeChordMul (A*B⁻¹) (B*C⁻¹)
 rw [show (A*B⁻¹)*(B*C⁻¹)=A*C⁻¹ by group] at h
 exact h.trans (add_le_add hA hB)
theorem alignedFinePureReadCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(e:Link n)
 (hWeak:crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ):
 chord ((R.pair U).Vf e*(R.pureRawReference432 U g e)⁻¹)≤2*R.d0+δ:=by
 have hA:=R.commonRawReferenceVfCap432 U hd hχ e
 have hB:=R.commonRawReferencePureCap432 U g δ hδ e hWeak
 let A:=(R.pair U).Vf e
 let B:=R.commonRawReference432 U e
 let C:=R.pureRawReference432 U g e
 have h:=nativeChordMul (A*B⁻¹) (B*C⁻¹)
 rw [show (A*B⁻¹)*(B*C⁻¹)=A*C⁻¹ by group] at h
 exact h.trans (add_le_add hA hB)
theorem rawColumnPurePathAdjointCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(x:Site n)(p:List Step)
 (hWeak:∀e∈actualRouteReads x p,crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (c e:Fin 3):
 ‖actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Vcolumn x p) c e-
   actualOldNativeAdjointBlock432 (signedTransport (R.pureRawReference432 U g) x p) c e‖≤
       2*(2*R.d0+δ)*(p.length:ℝ):=
 actualOldNativeLocalRouteAdjointDifference432 _ _ _ _ _
   (fun e he=>R.rawColumnPureReadCap432 U g δ hδ hd hχ e (hWeak e he)) c e
theorem alignedFinePurePathAdjointCap432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(x:Site n)(p:List Step)
 (hWeak:∀e∈actualRouteReads x p,crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (c e:Fin 3):
 ‖actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Vf x p) c e-
   actualOldNativeAdjointBlock432 (signedTransport (R.pureRawReference432 U g) x p) c e‖≤
       2*(2*R.d0+δ)*(p.length:ℝ):=
 actualOldNativeLocalRouteAdjointDifference432 _ _ _ _ _
   (fun e he=>R.alignedFinePureReadCap432 U g δ hδ hd hχ e (hWeak e he)) c e
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonReplicaGauge432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.rawColumnPurePathAdjointCap432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.alignedFinePurePathAdjointCap432
