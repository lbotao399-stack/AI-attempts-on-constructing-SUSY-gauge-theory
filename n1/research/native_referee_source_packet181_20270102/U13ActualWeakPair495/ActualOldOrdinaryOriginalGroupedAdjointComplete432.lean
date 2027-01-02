import ActualOldOrdinaryOriginalGroupedAdjointMass432
/-! Full grouped adjoint row/column on actual original path
rosters, including reverse Stokes term with a true spare rate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
variable {I J Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalGroupedAdjointComplete432
    (A F F2:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(U:Config N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (rF:ActualOldOrdinaryOriginalPathReserve432 (2*a) F F2)
    (hEA:actualOldOrdinaryPathEndpointSupport432 A siteI siteJ)(hEF:actualOldOrdinaryPathEndpointSupport432 F siteI siteJ)
    (hFlat:actualOldOrdinaryOriginalFlatPathScalar432 F)
    (hBall:∀i j p (v:XuGap.ActualFiniteSU2OverlapU01.Site N),
      nativeSupDist (siteJ j) (toNativeSite v)≤3*(canonicalRoute (A.lift i j p)).length+2→
      ∀i j:Fin 4,chord (plaquetteGroup U v i j)≤T)
    (x f:ℝ≥0∞)
    (hX:let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
      (∀i c,G.positiveRowMass i c≤x)∧(∀j e,G.positiveColumnMass j e≤x))
    (hF:(∀i c,F2.positiveRowMass i c≤f)∧(∀j e,F2.positiveColumnMass j e≤f))
    (i:I)(j:J)(c e:Fin 3):
    let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
    let C:=x+3*ENNReal.ofReal (4*T*(6/a)^2)*(3*f)
    D.positiveRowMass j e≤C ∧ D.positiveColumnMass i c≤C:=by
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  let D:=actualOldOrdinaryOriginalGroupedEnd432 N A.adj F.adj h.adj.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
  let C0:=ENNReal.ofReal (4*T*(6/a)^2)
  let P i j (p:A.Path i j):=actualOldOrdinaryOriginalPricedBlock432 F2 i j (rF.equiv i j (h.equiv i j p))
  have hR i:∑'j:J,∑'p:A.Path i j,P i j p≤3*f:=actualOldOrdinaryOriginalBlockRowReindex432 A F2 (fun i j=>(h.equiv i j).trans (rF.equiv i j)) f hF.1 i
  have hC j:∑'i:I,∑'p:A.Path i j,P i j p≤3*f:=actualOldOrdinaryOriginalBlockColumnReindex432 A F2 (fun i j=>(h.equiv i j).trans (rF.equiv i j)) f hF.2 j
  have hpoint i j (p:A.Path i j) c e:D.pricedEntry j i p c e≤G.pricedEntry i j p e c+C0*P i j p:=
    actualOldOrdinaryOriginalGroupedAdjointPathMass432 A F F2 h siteI siteJ U readF a T ha hT rF hEA hEF hFlat i j p c e (hBall i j p)
  constructor
  · change (∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,D.pricedEntry j i p e c)≤_
    refine (ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>ENNReal.tsum_le_tsum (fun p=>hpoint i j p e c)))).trans ?_
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    change G.positiveColumnMass j e+C0*(∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,P i j p)≤_
    have hc:C0*(∑'i:I,∑'c:Fin 3,∑'p:A.Path i j,P i j p)=(3*C0)*(∑'i:I,∑'p:A.Path i j,P i j p):=by
      simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ENNReal.tsum_mul_left,mul_assoc] <;> ac_rfl
    rw [hc]
    exact add_le_add (hX.2 j e) (mul_le_mul_left' (hC j) _)
  · change (∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,D.pricedEntry j i p e c)≤_
    refine (ENNReal.tsum_le_tsum (fun j=>ENNReal.tsum_le_tsum (fun e=>ENNReal.tsum_le_tsum (fun p=>hpoint i j p e c)))).trans ?_
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    change G.positiveRowMass i c+C0*(∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,P i j p)≤_
    have hc:C0*(∑'j:J,∑'e:Fin 3,∑'p:A.Path i j,P i j p)=(3*C0)*(∑'j:J,∑'p:A.Path i j,P i j p):=by
      simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,ENNReal.tsum_mul_left,mul_assoc] <;> ac_rfl
    rw [hc]
    exact add_le_add (hX.1 i c) (mul_le_mul_left' (hR i) _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedAdjointComplete432
