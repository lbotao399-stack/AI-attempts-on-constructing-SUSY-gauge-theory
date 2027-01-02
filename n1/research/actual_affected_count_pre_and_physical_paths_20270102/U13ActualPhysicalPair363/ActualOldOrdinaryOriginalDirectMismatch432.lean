import ActualOldOrdinaryOriginalTransportDifference432
import ActualOldOrdinaryOriginalFreeDirectColor432
/-! Same old direct End actual mismatch on the identical signed
stored path. The AP and free scalar are identical, multiply the
actual signed adjoint difference once, not an independent
positive-path envelope. The first-order price uses actual
relative weak link chord on the reads of that route. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryOriginalReadListLength432(N:ℕ)(x:Fin 4→ZMod N)(p:List Step):
    (actualOldOrdinaryOriginalReadList432 N x p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualOldOrdinaryOriginalReadList432,ih]

theorem actualOldOrdinaryOriginalAdjointTransportWeak432(N:ℕ)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(p:List Step)(δ:ℝ)(hδ:0≤δ)
    (h:∀e∈actualOldOrdinaryOriginalReadList432 N x p,actualOldNativeRelativeChord432 (A e) (B e)≤δ)
    (c e:Fin 3):
    ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N A x p) c e-
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N B x p) c e‖≤2*δ*p.length:=by
  have hh:=actualOldOrdinaryOriginalAdjointTransportRelative432 N A B x p c e
  apply hh.trans
  have hsum(l:List ((Fin 4→ZMod N)×Fin 4))(hl:∀e∈l,actualOldNativeRelativeChord432 (A e) (B e)≤δ):
      ((l.map (fun e=>actualOldNativeRelativeChord432 (A e) (B e))).sum)≤δ*l.length:=by
    induction l with
    | nil=>simp
    | cons e l ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      have he:=hl e List.mem_cons_self
      have hr:=ih (fun f hf=>hl f (List.mem_cons_of_mem e hf))
      linarith
  have hl:=hsum _ h
  rw [actualOldOrdinaryOriginalReadListLength432] at hl
  nlinarith

theorem actualOldOrdinaryOriginalDirectMismatchWeak432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(j k:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(c e:Fin 3)(δ:ℝ)(hδ:0≤δ)
    (h:∀e∈actualOldOrdinaryOriginalReadList432 N
      (if particle then actualOldOrdinaryOriginalSmoothRoot432 N M s.L y else x)
      (canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k).1 d particle)),
      actualOldNativeRelativeChord432 (A e) (B e)≤δ):
    ‖actualOldOrdinaryOriginalFreeDirectColor432 N M s tail A cut y x j k particle b μ d c e-
      actualOldOrdinaryOriginalFreeDirectColor432 N M s tail B cut y x j k particle b μ d c e‖≤
      ‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k)‖*
      (2*δ*(actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k).1 d particle):ℝ)):=by
  let r:=actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k
  let root:=actualOldOrdinaryOriginalSmoothRoot432 N M s.L y
  let start:=if particle then root else x
  let finish:=if particle then x else root
  let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d particle)
  let C:=actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r
  let P:=actualOldOrdinaryOriginalPathAP432 N cut start route
  let a:=adMatrix (actualOldOrdinaryOriginalPathTransport432 N A start route) c e
  let v:=adMatrix (actualOldOrdinaryOriginalPathTransport432 N B start route) c e
  have hp:‖P‖=1:=actualOldOrdinaryOriginalPathAPNorm432 _ _ _ _
  have ha:‖a-v‖≤2*δ*route.length:=
    actualOldOrdinaryOriginalAdjointTransportWeak432 N A B start route δ hδ h c e
  have hl:route.length=actualOrdinaryEllCoverLength432
       (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d particle):=
    canonicalRoute_length _
  change ‖(if actualOldOrdinaryOriginalRouteEnd432 N start route=finish then C*P*a else 0)-
    (if actualOldOrdinaryOriginalRouteEnd432 N start route=finish then C*P*v else 0)‖≤‖C‖*(2*δ*_)
  by_cases hEnd:actualOldOrdinaryOriginalRouteEnd432 N start route=finish
  · rw [if_pos hEnd,if_pos hEnd,←mul_sub,norm_mul,norm_mul,hp,mul_one,←hl]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  · rw [if_neg hEnd,if_neg hEnd,sub_self,norm_zero]
    positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalReadListLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAdjointTransportWeak432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalDirectMismatchWeak432
