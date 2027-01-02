import ActualOldOrdinaryOriginalStoredPath432
import ActualOldNativePathWeakAdjoint432
/-! Exact signed old transport difference on the identical route.
The leading old U step multiplies the suffix difference; the
true signed step difference multiplies the V suffix. Negative
stored step reads predecessor and uses inverse in each field.
No absolute value is taken before this signed identity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix Matrix.Norms.L2Operator BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryOriginalStepUnit432(N:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(s:Step):SU2:=
  match s with
  | .inl i=>U (x,i)
  | .inr i=>(U (x-Pi.single i 1,i))⁻¹

def actualOldOrdinaryOriginalTransportDelta432(N:ℕ)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N):List Step→Mat2
  | []=>0
  | s::p=>
    fundamental (actualOldOrdinaryOriginalStepUnit432 N U x s)*
      actualOldOrdinaryOriginalTransportDelta432 N U V (actualOldOrdinaryOriginalStepEnd432 N x s) p+
    (fundamental (actualOldOrdinaryOriginalStepUnit432 N U x s)-
      fundamental (actualOldOrdinaryOriginalStepUnit432 N V x s))*
      fundamental (actualOldOrdinaryOriginalPathTransport432 N V (actualOldOrdinaryOriginalStepEnd432 N x s) p)

theorem actualOldOrdinaryOriginalTransportDeltaEq432(N:ℕ)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(p:List Step):
    fundamental (actualOldOrdinaryOriginalPathTransport432 N U x p)-
      fundamental (actualOldOrdinaryOriginalPathTransport432 N V x p)=
      actualOldOrdinaryOriginalTransportDelta432 N U V x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalPathTransport432,actualOldOrdinaryOriginalTransportDelta432]
  | cons s p ih=>
    change fundamental (actualOldOrdinaryOriginalStepUnit432 N U x s*
        actualOldOrdinaryOriginalPathTransport432 N U (actualOldOrdinaryOriginalStepEnd432 N x s) p)-
      fundamental (actualOldOrdinaryOriginalStepUnit432 N V x s*
        actualOldOrdinaryOriginalPathTransport432 N V (actualOldOrdinaryOriginalStepEnd432 N x s) p)=_
    rw [fund_mul,fund_mul,actualOldOrdinaryOriginalTransportDelta432,←ih]
    noncomm_ring

theorem actualOldOrdinaryOriginalTransportRelative432(N:ℕ)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(p:List Step):
    actualOldNativeRelativeChord432 (actualOldOrdinaryOriginalPathTransport432 N U x p)
       (actualOldOrdinaryOriginalPathTransport432 N V x p)≤
    ((actualOldOrdinaryOriginalReadList432 N x p).map (fun e=>actualOldNativeRelativeChord432 (U e) (V e))).sum:=by
  induction p generalizing x with
  | nil=>simp [actualOldOrdinaryOriginalPathTransport432,actualOldOrdinaryOriginalReadList432,
      actualOldNativeRelativeChordNorm432]
  | cons s p ih=>
    have hs:actualOldNativeRelativeChord432 (actualOldOrdinaryOriginalStepUnit432 N U x s)
        (actualOldOrdinaryOriginalStepUnit432 N V x s)=
        actualOldNativeRelativeChord432 (U (actualOldOrdinaryOriginalStoredRead432 N x s))
          (V (actualOldOrdinaryOriginalStoredRead432 N x s)):=by
      cases s <;> simp [actualOldOrdinaryOriginalStepUnit432,actualOldOrdinaryOriginalStoredRead432,
        actualOldNativeRelativeChordInv432]
    change actualOldNativeRelativeChord432 (actualOldOrdinaryOriginalStepUnit432 N U x s*
        actualOldOrdinaryOriginalPathTransport432 N U (actualOldOrdinaryOriginalStepEnd432 N x s) p)
      (actualOldOrdinaryOriginalStepUnit432 N V x s*
        actualOldOrdinaryOriginalPathTransport432 N V (actualOldOrdinaryOriginalStepEnd432 N x s) p)≤_
    simp only [actualOldOrdinaryOriginalReadList432,List.map_cons,List.sum_cons]
    exact (actualOldNativeRelativeChordMul432 _ _ _ _).trans (add_le_add (le_of_eq hs) (ih _))

theorem actualOldOrdinaryOriginalAdjointTransportRelative432(N:ℕ)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (x:Fin 4→ZMod N)(p:List Step)(a b:Fin 3):
    ‖adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x p) a b-
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N V x p) a b‖≤
      2*((actualOldOrdinaryOriginalReadList432 N x p).map (fun e=>actualOldNativeRelativeChord432 (U e) (V e))).sum:=by
  exact (actualAdjointEntryChord _ _ a b).trans
    (mul_le_mul_of_nonneg_left (actualOldOrdinaryOriginalTransportRelative432 N U V x p) (by norm_num))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTransportDeltaEq432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTransportRelative432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAdjointTransportRelative432
