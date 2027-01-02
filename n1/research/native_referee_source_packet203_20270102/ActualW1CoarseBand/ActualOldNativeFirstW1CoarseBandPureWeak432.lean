import ActualOldNativeFirstW1CorrectorCoarsePurePrice432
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
variable {m:ℕ}[NeZero m]
theorem actualOldNativePureBandDifferenceZero432(g:Site m→SU2)(x:Site m)(p:ActualOldNativeTwoBandPaths432):
 actualOldNativeBandColorDifference432 (gaugeFrame g (fun _=>1)) x p=0:=by
 have hNet:∀i,signedNet (actualOldNativeBandJoinedRoute432 p) i=actualOldNativeBandTotalLift432 p i:=by
   intro i
   simp [actualOldNativeBandJoinedRoute432,actualOldNativeBandRoute432,actualOldNativeBandTotalLift432,
       signedNet_append,actualOrderedLiftNet]
 have hEnd:endSigned x (actualOldNativeBandComparisonRoute432 p)=endSigned x (actualOldNativeBandJoinedRoute432 p):=
   actualOldNativeCommonCanonicalSameNetEnd432 x (actualOldNativeBandJoinedRoute432 p) _ hNet
 unfold actualOldNativeBandColorDifference432
 rw [actualOldNativePureGaugePath432,actualOldNativePureGaugePath432,hEnd,sub_self]
theorem actualOldNativePureBandCappedDifferenceZero432(g:Site m→SU2)(x:Site m)(p:ActualOldNativeTwoBandPaths432)(η K:ℝ):
 actualOldNativeBandCappedDifference432 (gaugeFrame g (fun _=>1)) x η K p=0:=by
 unfold actualOldNativeBandCappedDifference432
 rw [actualOldNativePureBandDifferenceZero432]
 exact smul_zero _
theorem actualOldNativePureBandErrorZero432{Read:Type}
 (F:LiftVector→Fin 4→Fin 4→ℂ)(g:Site m→SU2)(cut:NativeSite m)(η K:ℝ)
 (readF:Link m→List Read)(stride:ℕ)(a:ℝ)(x y:ActualOldNativeSpinSite432 m)
 (p:ActualOldNativeTwoBandPaths432×Fin 4):
 (actualOldNativeBandError432 F (gaugeFrame g (fun _=>1)) cut η K readF stride a).coeff x y p=0:=by
 classical
 dsimp only [actualOldNativeBandError432]
 split
 · rw [actualOldNativePureBandCappedDifferenceZero432,smul_zero]
 · rfl
variable {n:ℕ}[NeZero n]{FineCell CoarseCell:Type}
attribute [local instance] Classical.propDecidable
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem coarseBandTransportPureOnePrice432{Read:Type}(U:Config n)(g:Site m→SU2)(δ:ℝ)
 (cut:NativeSite m)(readF:Link m→List Read)(a:ℝ)
 (x y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeBandPath432)
 (hWeak:∀e∈actualRouteReads x.1 (actualOldNativeBandRoute432 p),
    chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (c e:Fin 3):
 let F:=actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth
 let A:=actualOldNativeBandTransport432 F (R.pair U).Ustar cut readF R.L a
 let Q:=actualOldNativeBandTransport432 F (gaugeFrame g (fun _=>1)) cut readF R.L a
 let l:ℝ:=(actualOldNativeBandRoute432 p).length
 ‖A.coeff x y p c e-Q.coeff x y p c e‖*A.weight x y p≤
 if endSigned x.1 (actualOldNativeBandRoute432 p)=y.1 then
   ‖F p.1 x.2 y.2/24‖*2*δ*l*Real.exp (a*R.L*l) else 0:=by
 classical
 let route:=actualOldNativeBandRoute432 p
 dsimp only [actualOldNativeBandTransport432]
 by_cases h:endSigned x.1 route=y.1
 · rw [if_pos h,if_pos h,if_pos h]
   change ‖(actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth p.1 x.2 y.2/24*
     actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route))*
     actualOldNativeAdjointBlock432 (signedTransport (R.pair U).Ustar x.1 route) c e-
     (actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth p.1 x.2 y.2/24*
     actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route))*
     actualOldNativeAdjointBlock432 (signedTransport (gaugeFrame g (fun _=>1)) x.1 route) c e‖*
     Real.exp (a*R.L*route.length)≤_
   rw [←mul_sub,norm_mul,norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
   have hP:=R.coarsePurePathAdjointCap432 U g δ x.1 route hWeak c e
   calc
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) (Real.exp_pos _).le
    _=_:=by ring
 · rw [if_neg h,if_neg h,if_neg h]
   simp
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePureBandErrorZero432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.coarseBandTransportPureOnePrice432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {m:ℕ}[NeZero m]
theorem actualOldNativeIdentityTransport432(x:Site m)(p:List Step):
 signedTransport (fun _:Link m=>1) x p=1:=by
 induction p generalizing x with
 | nil=>rfl
 | cons s p ih=>cases s <;> simp [signedTransport,stepUnit,ih]
theorem actualOldNativePureBandTransportFactor432{Read:Type}
 (F:LiftVector→Fin 4→Fin 4→ℂ)(g:Site m→SU2)(cut:NativeSite m)
 (readF:Link m→List Read)(stride:ℕ)(a:ℝ)(x y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeBandPath432):
 (actualOldNativeBandTransport432 F (gaugeFrame g (fun _=>1)) cut readF stride a).coeff x y p=
 (actualOldNativeBandTransport432 F (fun _=>1) cut readF stride a).coeff x y p*
   actualOldNativeAdjointBlock432 (g x.1*(g y.1)⁻¹):=by
 classical
 let route:=actualOldNativeBandRoute432 p
 dsimp only [actualOldNativeBandTransport432]
 by_cases h:endSigned x.1 route=y.1
 · rw [if_pos h,if_pos h,actualOldNativePureGaugePath432,actualOldNativeIdentityTransport432]
   change (F p.1 x.2 y.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route))•
      actualOldNativeAdjointBlock432 (g x.1*(g (endSigned x.1 route))⁻¹)=_
   rw [h]
   have h1:actualOldNativeAdjointBlock432 (1:SU2)=1:=adjoint_one
   rw [h1,smul_mul_assoc,one_mul]
 · rw [if_neg h,if_neg h,zero_mul]
variable {n:ℕ}[NeZero n]{FineCell CoarseCell:Type}
attribute [local instance] Classical.propDecidable
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem coarseBandCappedDifferenceWeak432(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)
 (x:Site m)(p:ActualOldNativeTwoBandPaths432)(η K:ℝ)
 (hWeak1:∀e∈actualRouteReads x (actualOldNativeBandJoinedRoute432 p),
    chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (hWeak2:∀e∈actualRouteReads x (actualOldNativeBandComparisonRoute432 p),
    chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (c e:Fin 3):
 ‖actualOldNativeBandCappedDifference432 (R.pair U).Ustar x η K p c e‖≤
    2*δ*((actualOldNativeBandJoinedRoute432 p).length+(actualOldNativeBandComparisonRoute432 p).length):=by
 let p1:=actualOldNativeBandJoinedRoute432 p
 let p2:=actualOldNativeBandComparisonRoute432 p
 let V:=(R.pair U).Ustar
 let W:Config m:=gaugeFrame g (fun _=>1)
 have h1:=R.coarsePurePathAdjointCap432 U g δ x p1 hWeak1 c e
 have h2:=R.coarsePurePathAdjointCap432 U g δ x p2 hWeak2 c e
 have h0:actualOldNativeAdjointBlock432 (signedTransport W x p1)=
     actualOldNativeAdjointBlock432 (signedTransport W x p2):=
   sub_eq_zero.mp (actualOldNativePureBandDifferenceZero432 g x p)
 let a:=actualOldNativeAdjointBlock432 (signedTransport V x p1) c e
 let b:=actualOldNativeAdjointBlock432 (signedTransport V x p2) c e
 let q:=actualOldNativeAdjointBlock432 (signedTransport W x p1) c e
 have hq:q=actualOldNativeAdjointBlock432 (signedTransport W x p2) c e:=congrArg (fun A=>A c e) h0
 have h2':‖b-q‖≤2*δ*p2.length:=by rw [hq];exact h2
 have hΔ:‖a-b‖≤2*δ*((p1.length:ℝ)+p2.length):=by
   calc
    _=‖(a-q)+(q-b)‖:=by ring_nf
    _≤‖a-q‖+‖q-b‖:=norm_add_le _ _
    _≤_:=by rw [norm_sub_rev q b];linarith
 unfold actualOldNativeBandCappedDifference432
 change ‖(actualOldNativeBareBlockProfile432
    (actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 V x p)/
     actualOldNativeBandDifferenceScale432 η K p):ℂ)*(a-b)‖≤_
 rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
 have hχ0:0≤actualOldNativeBareBlockProfile432
    (actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 V x p)/
     actualOldNativeBandDifferenceScale432 η K p):=Real.smoothTransition.nonneg _
 have hχ1:actualOldNativeBareBlockProfile432
    (actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 V x p)/
     actualOldNativeBandDifferenceScale432 η K p)≤1:=Real.smoothTransition.le_one _
 rw [abs_of_nonneg hχ0]
 exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hΔ
theorem coarseBandErrorPureOnePrice432{Read:Type}(U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)
 (cut:NativeSite m)(readF:Link m→List Read)(η K a:ℝ)
 (x y:ActualOldNativeSpinSite432 m)(p:ActualOldNativeTwoBandPaths432×Fin 4)
 (hWeak1:∀e∈actualRouteReads x.1 (actualOldNativeBandJoinedRoute432 p.1),
    chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (hWeak2:∀e∈actualRouteReads x.1 (actualOldNativeBandComparisonRoute432 p.1),
    chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ)
 (c e:Fin 3):
 let F:=actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth
 let A:=actualOldNativeBandError432 F (R.pair U).Ustar cut η K readF R.L a
 let Q:=actualOldNativeBandError432 F (gaugeFrame g (fun _=>1)) cut η K readF R.L a
 let l:ℝ:=(actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length
 ‖A.coeff x y p c e-Q.coeff x y p c e‖*A.weight x y p≤
 if endSigned x.1 (actualOldNativeBandJoinedRoute432 p.1)=y.1 then
   ‖F p.1.1.1 x.2 p.2*F p.1.2.1 p.2 y.2/(24:ℂ)^2‖*2*δ*l*
    Real.exp (a*R.L*l) else 0:=by
 classical
 dsimp only
 rw [actualOldNativePureBandErrorZero432]
 simp only [Matrix.zero_apply,sub_zero]
 dsimp only [actualOldNativeBandError432]
 by_cases h:endSigned x.1 (actualOldNativeBandJoinedRoute432 p.1)=y.1
 · rw [if_pos h,if_pos h]
   change ‖(actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth p.1.1.1 x.2 p.2*
    actualOldNativeOccupiedSpinFourier432 R.L R.hL .smooth p.1.2.1 p.2 y.2/(24:ℂ)^2*
    actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 (actualOldNativeBandJoinedRoute432 p.1)))*
    actualOldNativeBandCappedDifference432 (R.pair U).Ustar x.1 η K p.1 c e‖*
    Real.exp (a*R.L*((actualOldNativeBandJoinedRoute432 p.1).length+
       (actualOldNativeBandComparisonRoute432 p.1).length))≤_
   rw [norm_mul,norm_mul,actualOldNativeCorrectorAPNorm432,mul_one]
   have he:=R.coarseBandCappedDifferenceWeak432 U g δ hδ x.1 p.1 η K hWeak1 hWeak2 c e
   calc
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _)) (Real.exp_pos _).le
    _=_:=by push_cast;ring
 · rw [if_neg h,if_neg h]
   simp
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePureBandTransportFactor432
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.coarseBandErrorPureOnePrice432
