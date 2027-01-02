import ActualOldOrdinaryStationaryLiftGradientCancel432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryStationaryLiftStoredReadSummable432(x:Site N)(j:Fin 4)(c:LiftVector→ℝ)(hc:Summable (fun d:LiftVector=>|c d|))(B:Cochain N):
    Summable (fun d:LiftVector=>c d*B (endSigned x (canonicalRoute d),j)):=by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hc.mul_right (actualOldOrdinaryStationaryCochainMass432 B))
  intro d;rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (actualOldOrdinaryStationaryStoredCochainBound432 B _) (abs_nonneg _)
theorem actualOldOrdinaryStationaryLiftRootedSignedEval432(b:Fin 4→Bool)(x:Site N)(A:Cochain N)(c:LiftVector→Fin 4→ℝ)
    (hAbs:∀j:Fin 4,Summable (fun d:LiftVector=>|c d j|))
    (hDiv:∀d:LiftVector,(∑j:Fin 4,(c (d-Pi.single j 1) j-c d j))=0):
    let y:=fun d:LiftVector=>endSigned x (canonicalRoute d)
    (∑j:Fin 4,∑'d:LiftVector,c d j*A (y d,j))=
      (∑j:Fin 4,∑'d:LiftVector,c d j*sumSigned A x (actualOldOrdinaryStationaryWroute432 b x (y d,j)))+
      (∑j:Fin 4,∑'d:LiftVector,c d j*((actualOldOrdinaryStationaryRootHits432 b x (y d,j)).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum):=by
  intro y
  let W:Cochain N:=fun e=>sumSigned A x (actualOldOrdinaryStationaryWroute432 b x e)
  let F:Cochain N:=fun e=>((actualOldOrdinaryStationaryRootHits432 b x e).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum
  let φ:=fun v:Site N=>sumSigned A x (actualOldOrdinaryStationaryShortestRoute432 b x v)
  let G:Cochain N:=gradient φ
  have hE(e:Link N):A e=W e+F e+G e:=by
    have hh:=actualOldOrdinaryStationaryRootHitsEval432 b x e A
    change A e-G e=W e+F e at hh
    linarith
  have hW(j:Fin 4):Summable (fun d:LiftVector=>c d j*W (y d,j)):=actualOldOrdinaryStationaryLiftStoredReadSummable432 x j (fun d=>c d j) (hAbs j) W
  have hF(j:Fin 4):Summable (fun d:LiftVector=>c d j*F (y d,j)):=actualOldOrdinaryStationaryLiftStoredReadSummable432 x j (fun d=>c d j) (hAbs j) F
  have hG(j:Fin 4):Summable (fun d:LiftVector=>c d j*G (y d,j)):=actualOldOrdinaryStationaryLiftStoredReadSummable432 x j (fun d=>c d j) (hAbs j) G
  have hz:(∑j:Fin 4,∑'d:LiftVector,c d j*G (y d,j))=0:=actualOldOrdinaryStationaryLiftGradientCancel432 x φ c hAbs hDiv
  change (∑j:Fin 4,∑'d:LiftVector,c d j*A (y d,j))=(∑j:Fin 4,∑'d:LiftVector,c d j*W (y d,j))+(∑j:Fin 4,∑'d:LiftVector,c d j*F (y d,j))
  calc
    _=∑j:Fin 4,∑'d:LiftVector,((c d j*W (y d,j)+c d j*F (y d,j))+c d j*G (y d,j)):=by
      apply Finset.sum_congr rfl;intro j _;apply tsum_congr;intro d;rw [hE];ring
    _=∑j:Fin 4,(((∑'d:LiftVector,c d j*W (y d,j))+(∑'d:LiftVector,c d j*F (y d,j)))+(∑'d:LiftVector,c d j*G (y d,j))):=by
      apply Finset.sum_congr rfl;intro j _
      rw [((hW j).add (hF j)).tsum_add (hG j),(hW j).tsum_add (hF j)]
    _=_:=by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hz,add_zero]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryLiftStoredReadSummable432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryLiftRootedSignedEval432
