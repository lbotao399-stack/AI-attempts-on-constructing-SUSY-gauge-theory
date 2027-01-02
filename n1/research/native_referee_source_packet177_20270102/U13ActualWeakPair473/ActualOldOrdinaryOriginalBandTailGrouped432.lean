import ActualOldOrdinaryOriginalBandTailSmall432
import ActualOldOrdinaryOriginalLeafShapes432
import ActualOldOrdinaryOriginalLeafReserve432
import ActualOldOrdinaryOriginalGroupedZeroReserve432
/-! Actual positive binomial degree branch (k+1) has literal zero flat
coefficients, not omitted path labels. Extra grouped canonical weight
is paid by actual doubled rate before row/column absolute bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

def actualOldOrdinaryOriginalBandTailShape432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalBandTailBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandTailBank432 N steps V cut η K readF stride a):=by
  let hA:=actualOldOrdinaryOriginalBandTransportShape432 N steps U V cut readF stride a
  let hE:=actualOldOrdinaryOriginalBandErrorShape432 N steps U V cut η K readF stride a
  unfold actualOldOrdinaryOriginalBandTailBank432
  exact (hA.mul (ActualOldOrdinaryOriginalShape432.series (fun k=>hE.pow (k+1)) _ _)).scale (1/2) (1/2)

def actualOldOrdinaryOriginalBandTailReserve432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalBandTailBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandTailBank432 N steps U cut η K readF stride (2*a)):=by
  let hA:=actualOldOrdinaryOriginalBandTransportReserve432 N steps U cut readF stride a ha
  let hE:=actualOldOrdinaryOriginalBandErrorReserve432 N steps U cut η K readF stride a ha
  unfold actualOldOrdinaryOriginalBandTailBank432
  exact (hA.mul ha (ActualOldOrdinaryOriginalPathReserve432.series (fun k=>hE.pow ha (k+1)) _)).scale (1/2)

theorem actualOldOrdinaryOriginalBandTailFlatZero432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (i j:ActualOldOrdinaryOriginalNativeSpin432 N)
    (p:(actualOldOrdinaryOriginalBandTailBank432 N steps (fun _=>1) cut η K readF stride a).Path i j):
    (actualOldOrdinaryOriginalBandTailBank432 N steps (fun _=>1) cut η K readF stride a).coeff i j p=0:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps (fun _=>1) cut readF stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 N steps (fun _=>1) cut η K readF stride a
  change (Σ k:ActualOldOrdinaryOriginalNativeSpin432 N,A.Path i k ×
    (Σ n:ℕ,Σ l:ActualOldOrdinaryOriginalNativeSpin432 N,E.Path k l × (E.pow n).Path l j)) at p
  rcases p with ⟨k,f,n,l,q,r⟩
  change (1/2:ℂ) • (A.coeff i k f * (actualOldOrdinaryOriginalBandBinomial432 (n+1) •
    (E.coeff k l q * (E.pow n).coeff l j r)))=0
  have hq:E.coeff k l q=0:=actualOldOrdinaryOriginalBandErrorFlat432 N steps cut η K readF stride a k l q
  rw [hq]
  simp

theorem actualOldOrdinaryOriginalBandTailGroupedMass432(N M:ℕ)[NeZero M](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)(η K:ℝ)
    (readC:((Fin 4→ZMod M)×Fin 4)→List Read)(stride:ℕ)(a B σ:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*(2*a)*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (hSmall:12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2≤(2:ℝ≥0∞)⁻¹)
    (site:ActualOldOrdinaryOriginalNativeSpin432 M→Fin 4→ZMod N)(Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(x:ActualOldOrdinaryOriginalNativeSpin432 M)(c:Fin 3):
    let T:=actualOldOrdinaryOriginalBandTailBank432 M steps U cut η K readC stride a
    let F:=actualOldOrdinaryOriginalBandTailBank432 M steps (fun _=>1) cut η K readC stride a
    let S:=actualOldOrdinaryOriginalBandTailShape432 M steps U (fun _=>1) cut η K readC stride a
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N T F S.equiv site Vcolumn readF a
    let A0:=12*ENNReal.ofReal B*ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ)
    let E0:=12*ENNReal.ofReal (8*K*η*B^2)*(ENNReal.ofReal (actualOldOrdinaryBandShellMass432 σ))^2
    let C:=ENNReal.ofReal ‖(1/2:ℂ)‖*(A0*(2*E0))
    G.positiveRowMass x c≤C ∧ G.positiveColumnMass x c≤C:=by
  let hR:=actualOldOrdinaryOriginalBandTailReserve432 M steps U cut η K readC stride a ha
  let hS:=actualOldOrdinaryOriginalBandTailShape432 M steps U (fun _=>1) cut η K readC stride a
  have hZ:=actualOldOrdinaryOriginalBandTailFlatZero432 M steps cut η K readC stride a
  have hG:=actualOldOrdinaryOriginalGroupedZeroMassReserve432 N a hR hS.equiv hZ site Vcolumn readF x x c c
  have hT:=actualOldOrdinaryOriginalBandTailMass432 M steps U cut η K readC stride (2*a) B σ (by positivity) hB hσ hη hK hstride hF hSmall x c
  exact ⟨hG.1.trans hT.1,hG.2.trans hT.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTailShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTailReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTailFlatZero432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTailGroupedMass432
