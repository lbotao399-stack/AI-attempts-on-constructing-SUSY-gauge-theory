import ActualOldOrdinaryOriginalPathEndpointSupport432
import ActualOldOrdinaryOriginalBandPathPrice432
import ActualOldOrdinaryOriginalContourCorrectorBank432
import ActualOldOrdinaryOriginalCommonRoot432
/-! Actual physical leaf endpoints in the common fine lift. Fine
and coarse sign bands, literal column and corrector; true coarse
parent modular cast, never independent endpoint or disappearing labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

theorem actualOldOrdinaryOriginalSmoothRootLift432(N M L:ℕ)[NeZero M](hNM:N=L*M)
    (x y:Fin 4→ZMod M)(d:LiftVector)(h:∀μ,y μ=x μ+(d μ:ZMod M))(i:Fin 4):
    actualOldOrdinaryOriginalSmoothRoot432 N M L y i=
      actualOldOrdinaryOriginalSmoothRoot432 N M L x i+(((L:ℤ)*d i:ℤ):ZMod N):=by
  have hy:y i=((((x i).val:ℤ)+d i:ℤ):ZMod M):=by
    rw [h i,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold actualOldOrdinaryOriginalSmoothRoot432
  rw [hy]
  simp only [Nat.cast_add,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  have hh:=actualOldOrdinaryOriginalParentLiftCast432 N M L hNM (((x i).val:ℤ)+d i)
  simp only [Int.cast_mul,Int.cast_natCast] at hh
  rw [hh,Int.cast_add,Int.cast_natCast]
  ring

theorem actualOldOrdinaryOriginalVariableColumnEndpoint432{Read:Type}(N M L m:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a)
      Prod.fst (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  intro x y p hp i
  have he:actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalVariableColumnRoute432 L m p)=
      actualOldOrdinaryOriginalSmoothRoot432 N M L y.1 ∧ x.2=y.2:=by
    by_contra h
    apply hp
    simp [actualOldOrdinaryOriginalVariableColumnBank432,h]
  have hh:=congrFun he.1 i
  rw [actualOldOrdinaryOriginalRouteNet432,actualOldOrdinaryOriginalVariableColumnLift432] at hh
  exact hh.symm

theorem actualOldOrdinaryOriginalBandTransportEndpoint432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF 1 a) Prod.fst Prod.fst:=by
  intro x y p hp i
  have he:actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)=y.1:=by
    by_contra h;apply hp;simp [actualOldOrdinaryOriginalBandTransportBank432,h]
  have hh:=congrFun he i
  rw [actualOldOrdinaryOriginalBandOrderedEndpoint432] at hh
  simpa [actualOldOrdinaryOriginalBandTransportBank432] using hh.symm

theorem actualOldOrdinaryOriginalBandCoarseTransportEndpoint432{Read:Type}(N M L:ℕ)[NeZero M](hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)
    (readF:((Fin 4→ZMod M)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandTransportBank432 M steps U cut readF L a)
      (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  intro x y p hp i
  have he:actualOldOrdinaryOriginalRouteEnd432 M x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)=y.1:=by
    by_contra h;apply hp;simp [actualOldOrdinaryOriginalBandTransportBank432,h]
  apply actualOldOrdinaryOriginalSmoothRootLift432 N M L hNM x.1 y.1 p.1
  intro μ
  have hh:=congrFun he μ
  rw [actualOldOrdinaryOriginalBandOrderedEndpoint432] at hh
  exact hh.symm

theorem actualOldOrdinaryOriginalCorrectorEndpointSupport432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a)
      (actualOldOrdinaryOriginalContourFineSite432 N M s.L) (actualOldOrdinaryOriginalContourFineSite432 N M s.L):=by
  intro i j p hp μ
  have he:actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i j p:=by
    by_contra h;apply hp;simp [actualOldOrdinaryOriginalContourCorrectorBank432,h]
  unfold actualOldOrdinaryOriginalContourEndpoint432 at he
  have hh:=congrFun he μ
  rw [actualOldOrdinaryOriginalRouteNet432,canonicalRoute_net] at hh
  exact hh.symm

theorem actualOldOrdinaryOriginalBandErrorEndpoint432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF 1 a) Prod.fst Prod.fst:=by
  intro x y p hp i
  have he:actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryBandJoinedRoute432 p.1)=y.1:=by
    by_contra h;apply hp;simp [actualOldOrdinaryOriginalBandErrorBank432,h]
  have hh:=congrFun he i
  rw [actualOldOrdinaryBandJoinedEndpoint432] at hh
  simpa [actualOldOrdinaryOriginalBandErrorBank432] using hh.symm

theorem actualOldOrdinaryOriginalBandCoarseErrorEndpoint432{Read:Type}(N M L:ℕ)[NeZero M](hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)(η K:ℝ)
    (readF:((Fin 4→ZMod M)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandErrorBank432 M steps U cut η K readF L a)
      (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  intro x y p hp i
  have he:actualOldOrdinaryOriginalRouteEnd432 M x.1 (actualOldOrdinaryBandJoinedRoute432 p.1)=y.1:=by
    by_contra h;apply hp;simp [actualOldOrdinaryOriginalBandErrorBank432,h]
  apply actualOldOrdinaryOriginalSmoothRootLift432 N M L hNM x.1 y.1 (actualOldOrdinaryBandTotalLift432 p.1)
  intro μ
  have hh:=congrFun he μ
  rw [actualOldOrdinaryBandJoinedEndpoint432] at hh
  exact hh.symm

theorem actualOldOrdinaryOriginalBandProjectionEndpoint432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF 1 a) Prod.fst Prod.fst:=by
  unfold actualOldOrdinaryOriginalBandProjectionBank432
  apply actualOldOrdinaryPathEndpointScale432
  apply actualOldOrdinaryPathEndpointAdd432
  · exact actualOldOrdinaryPathEndpointOne432 Prod.fst
  · apply actualOldOrdinaryPathEndpointMul432
    · exact actualOldOrdinaryOriginalBandTransportEndpoint432 N steps U cut readF a
    · apply actualOldOrdinaryPathEndpointSeries432
      intro n
      exact actualOldOrdinaryPathEndpointPow432 _ _ (actualOldOrdinaryOriginalBandErrorEndpoint432 N steps U cut η K readF a) n

theorem actualOldOrdinaryOriginalBandCoarseProjectionEndpoint432{Read:Type}(N M L:ℕ)[NeZero M](hNM:N=L*M)
    (steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)(η K:ℝ)
    (readF:((Fin 4→ZMod M)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBandProjectionBank432 M steps U cut η K readF L a)
      (fun x=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) (fun y=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1):=by
  unfold actualOldOrdinaryOriginalBandProjectionBank432
  apply actualOldOrdinaryPathEndpointScale432
  apply actualOldOrdinaryPathEndpointAdd432
  · exact actualOldOrdinaryPathEndpointOne432 _
  · apply actualOldOrdinaryPathEndpointMul432
    · exact actualOldOrdinaryOriginalBandCoarseTransportEndpoint432 N M L hNM steps U cut readF a
    · apply actualOldOrdinaryPathEndpointSeries432
      intro n
      exact actualOldOrdinaryPathEndpointPow432 _ _ (actualOldOrdinaryOriginalBandCoarseErrorEndpoint432 N M L hNM steps U cut η K readF a) n
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalSmoothRootLift432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalVariableColumnEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandCoarseTransportEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorEndpointSupport432

#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandCoarseErrorEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandProjectionEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandCoarseProjectionEndpoint432
