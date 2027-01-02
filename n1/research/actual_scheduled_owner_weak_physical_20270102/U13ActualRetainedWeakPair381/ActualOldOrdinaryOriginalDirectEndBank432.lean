import ActualOldOrdinaryOriginalGroupedEnd432
import ActualOldOrdinaryOriginalFreeDirectColor432
/-! Literal old direct free particle/hole whole-color path bank
from recovered historical SharpOpenPath source. Native SU2 color,
same reconstructed actual variable-history scalar Fourier coeff,
actual signed route, endpoint, AP, complete mapped reads and
weight; path color remains whole until final resolver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
set_option maxHeartbeats 1500000

abbrev ActualOldOrdinaryOriginalNativeSpin432(N:ℕ):= (Fin 4→ZMod N)×Fin 4

def actualOldOrdinaryOriginalFreeEndBank432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(particle:Bool):
    ActualCountableColorPath
      (ActualOldOrdinaryOriginalNativeSpin432 (if particle then M else N))
      (ActualOldOrdinaryOriginalNativeSpin432 (if particle then N else M)) Read :=
  match particle with
  | true =>
    { Path:=fun _ _=>LiftVector
      coeff:=fun i j d=>
        let r:=actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL j.1 j.2
        let x:=actualOldOrdinaryOriginalSmoothRoot432 N M s.L i.1
        let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d true)
        if actualOldOrdinaryOriginalRouteEnd432 N x route=j.1 then
          (actualOldOrdinaryActualEndOrderRead432 s tail i.2 true false 0 d r*
            actualOldOrdinaryOriginalPathAP432 N cut x route)•
            adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x route)
        else 0
      lift:=fun i j d=>actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL j.1 j.2).1 d true
      reads:=fun i j d=>(actualOldOrdinaryOriginalReadList432 N
        (actualOldOrdinaryOriginalSmoothRoot432 N M s.L i.1)
          (canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
            (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL j.1 j.2).1 d true))).flatMap readF
      weight:=fun i j d=>Real.exp (a*(canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL j.1 j.2).1 d true)).length)
      weight_nonneg:=fun _ _ _=>(Real.exp_pos _).le }
  | false =>
    { Path:=fun _ _=>LiftVector
      coeff:=fun i j d=>
        let r:=actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL i.1 i.2
        let route:=canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d false)
        if actualOldOrdinaryOriginalRouteEnd432 N i.1 route=actualOldOrdinaryOriginalSmoothRoot432 N M s.L j.1 then
          (actualOldOrdinaryActualEndOrderRead432 s tail j.2 false false 0 d r*
            actualOldOrdinaryOriginalPathAP432 N cut i.1 route)•
            adMatrix (actualOldOrdinaryOriginalPathTransport432 N U i.1 route)
        else 0
      lift:=fun i j d=>actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL i.1 i.2).1 d false
      reads:=fun i j d=>(actualOldOrdinaryOriginalReadList432 N i.1
          (canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
            (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL i.1 i.2).1 d false))).flatMap readF
      weight:=fun i j d=>Real.exp (a*(canonicalRoute (actualOldOrdinaryOriginalFreeLift432 s.L
        (actualOldOrdinaryOriginalFineCellIndex432 N s.L s.hL i.1 i.2).1 d false)).length)
      weight_nonneg:=fun _ _ _=>(Real.exp_pos _).le }

theorem actualOldOrdinaryOriginalParticleBankEntry432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i:ActualOldOrdinaryOriginalNativeSpin432 M)(j:ActualOldOrdinaryOriginalNativeSpin432 N)
    (d:LiftVector)(c e:Fin 3):
    (actualOldOrdinaryOriginalFreeEndBank432 N M s tail U cut readF a true).coeff i j d c e=
      actualOldOrdinaryOriginalFreeDirectColor432 N M s tail U cut i.1 j.1 i.2 j.2 true false 0 d c e:=by
  unfold actualOldOrdinaryOriginalFreeEndBank432 actualOldOrdinaryOriginalFreeDirectColor432
  dsimp only []
  split <;> simp_all [Matrix.smul_apply,smul_eq_mul]

theorem actualOldOrdinaryOriginalHoleBankEntry432{Read:Type}(N M:ℕ)(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i:ActualOldOrdinaryOriginalNativeSpin432 N)(j:ActualOldOrdinaryOriginalNativeSpin432 M)
    (d:LiftVector)(c e:Fin 3):
    (actualOldOrdinaryOriginalFreeEndBank432 N M s tail U cut readF a false).coeff i j d c e=
      actualOldOrdinaryOriginalFreeDirectColor432 N M s tail U cut j.1 i.1 j.2 i.2 false false 0 d c e:=by
  unfold actualOldOrdinaryOriginalFreeEndBank432 actualOldOrdinaryOriginalFreeDirectColor432
  dsimp only []
  split <;> simp_all [Matrix.smul_apply,smul_eq_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalParticleBankEntry432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalHoleBankEntry432
