import ActualOldOrdinaryOriginalStoredPath432
import ActualOldOrdinaryOriginalFreeEndEndpoint432
/-! Native direct old physical free end, literal original
endpoint, AP, positive/negative stored path and actual adjoint
color block. Original scalar Fourier coeff from reconstructed
exact numerical bank; b=true differentiates only this scalar
coefficient along original signed carry, not the gauge transport.
Native color is actual native adMatrix; no different Paper
color-basis entry equality asserted. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
set_option maxHeartbeats 1000000

def actualOldOrdinaryOriginalFreeDirectColor432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(j k:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(c e:Fin 3):ℂ:=
  let r:=actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k
  let root:=actualOldOrdinaryOriginalSmoothRoot432 N M s.L y
  let start:=if particle then root else x
  let finish:=if particle then x else root
  let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d particle)
  if actualOldOrdinaryOriginalRouteEnd432 N start route=finish then
    actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r*
      actualOldOrdinaryOriginalPathAP432 N cut start route*
      adMatrix (actualOldOrdinaryOriginalPathTransport432 N U start route) c e
  else 0

theorem actualOldOrdinaryOriginalFreeDirectColorNorm432(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (y:Fin 4→ZMod M)(x:Fin 4→ZMod N)(j k:Fin 4)(particle b:Bool)(μ:Fin 4)
    (d:LiftVector)(c e:Fin 3):
    ‖actualOldOrdinaryOriginalFreeDirectColor432 N M s tail U cut y x j k particle b μ d c e‖≤
      ‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k)‖:=by
  unfold actualOldOrdinaryOriginalFreeDirectColor432
  dsimp only []
  split_ifs <;> first
  | (simp only [norm_mul,actualOldOrdinaryOriginalPathAPNorm432,mul_one]
     exact mul_le_of_le_one_right (norm_nonneg _) (actualOldOrdinaryOriginalTransportEntry432 _ _ _ _ _ _))
  | exact (by simpa only [norm_zero] using norm_nonneg (actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL x k)))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeDirectColorNorm432
