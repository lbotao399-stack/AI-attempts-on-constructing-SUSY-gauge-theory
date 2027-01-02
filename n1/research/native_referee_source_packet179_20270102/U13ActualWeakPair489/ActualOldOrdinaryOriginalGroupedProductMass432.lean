import ActualOldOrdinaryOriginalGroupedProductPathMass432
import ActualOldOrdinaryOriginalBlockProductMass432
/-! Complete positive mass of the genuine grouped product. Three
constituent terms, original Sigma intermediate labels, and only
the finite external color count. Actual same physical ball and
same occurrence rate-shifts, not a signed norm estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1700000
variable {I J K Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalGroupedProductCompleteMass432
    (A F FA1 FA2:ActualCountableColorPath I J Read)(B H B1 FH2:ActualCountableColorPath J K Read)
    (hA:ActualOldOrdinaryOriginalShape432 A F)(hB:ActualOldOrdinaryOriginalShape432 B H)
    (siteI:I→Fin 4→ZMod N)(siteJ:J→Fin 4→ZMod N)(siteK:K→Fin 4→ZMod N)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a T:ℝ)(ha:0<a)(hT:0≤T)
    (rB:ActualOldOrdinaryOriginalPathReserve432 a B B1)
    (rFA:ActualOldOrdinaryOriginalPathReserve432 a F FA1)
    (rFA2:ActualOldOrdinaryOriginalPathReserve432 (2*a) F FA2)
    (rFH2:ActualOldOrdinaryOriginalPathReserve432 (2*a) H FH2)
    (hEA:actualOldOrdinaryPathEndpointSupport432 A siteI siteJ)(hEF:actualOldOrdinaryPathEndpointSupport432 F siteI siteJ)
    (hFlatA:actualOldOrdinaryOriginalFlatPathScalar432 F)(hFlatB:actualOldOrdinaryOriginalFlatPathScalar432 H)
    (hBall:∀i j k p q (z:XuGap.ActualFiniteSU2OverlapU01.Site N),
      nativeSupDist (siteI i) (toNativeSite z)≤
       (canonicalRoute (A.lift i j p)++canonicalRoute (B.lift j k q)).length+
        2*(canonicalRoute (A.lift i j p+B.lift j k q)).length+2→
      ∀c e:Fin 4,chord (plaquetteGroup U z c e)≤T)
    (x y b f f2 h2:ℝ≥0∞)
    (hX:let G1:=actualOldOrdinaryOriginalGroupedEnd432 N A F hA.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
      (∀i c,G1.positiveRowMass i c≤x) ∧ (∀j e,G1.positiveColumnMass j e≤x))
    (hY:let G2:=actualOldOrdinaryOriginalGroupedEnd432 N B H hB.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
      (∀j c,G2.positiveRowMass j c≤y) ∧ (∀k e,G2.positiveColumnMass k e≤y))
    (hB1:(∀j c,B1.positiveRowMass j c≤b) ∧ (∀k e,B1.positiveColumnMass k e≤b))
    (hFA1:(∀i c,FA1.positiveRowMass i c≤f) ∧ (∀j e,FA1.positiveColumnMass j e≤f))
    (hFA2:(∀i c,FA2.positiveRowMass i c≤f2) ∧ (∀j e,FA2.positiveColumnMass j e≤f2))
    (hFH2:(∀j c,FH2.positiveRowMass j c≤h2) ∧ (∀k e,FH2.positiveColumnMass k e≤h2))
    (i:I)(k:K)(c e:Fin 3):
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul B) (F.mul H) (hA.mul hB).equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
    let C:=3*(3*(3*x)*(3*b)+3*(3*f)*(3*y)+ENNReal.ofReal (4*T*(6/a)^2)*(3*f2)*(3*h2))
    G.positiveRowMass i c≤C ∧ G.positiveColumnMass k e≤C:=by
  let G1:=actualOldOrdinaryOriginalGroupedEnd432 N A F hA.equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  let G2:=actualOldOrdinaryOriginalGroupedEnd432 N B H hB.equiv siteJ (actualOldOrdinaryOriginalTupleField432 U) readF a
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul B) (F.mul H) (hA.mul hB).equiv siteI (actualOldOrdinaryOriginalTupleField432 U) readF a
  let X i j (p:A.Path i j):=actualOldOrdinaryOriginalPricedBlock432 G1 i j p
  let Y j k (q:B.Path j k):=actualOldOrdinaryOriginalPricedBlock432 G2 j k q
  let R j k (q:B.Path j k):=actualOldOrdinaryOriginalPricedBlock432 B1 j k (rB.equiv j k q)
  let Q i j (p:A.Path i j):=actualOldOrdinaryOriginalPricedBlock432 FA1 i j (rFA.equiv i j (hA.equiv i j p))
  let Q2 i j (p:A.Path i j):=actualOldOrdinaryOriginalPricedBlock432 FA2 i j (rFA2.equiv i j (hA.equiv i j p))
  let R2 j k (q:B.Path j k):=actualOldOrdinaryOriginalPricedBlock432 FH2 j k (rFH2.equiv j k (hB.equiv j k q))
  let C0:=ENNReal.ofReal (4*T*(6/a)^2)
  have hx i:∑'j:J,∑'p:A.Path i j,X i j p≤3*x:=actualOldOrdinaryOriginalBlockRowMass432 G1 x hX.1 i
  have hx' j:∑'i:I,∑'p:A.Path i j,X i j p≤3*x:=actualOldOrdinaryOriginalBlockColumnMass432 G1 x hX.2 j
  have hy j:∑'k:K,∑'q:B.Path j k,Y j k q≤3*y:=actualOldOrdinaryOriginalBlockRowMass432 G2 y hY.1 j
  have hy' k:∑'j:J,∑'q:B.Path j k,Y j k q≤3*y:=actualOldOrdinaryOriginalBlockColumnMass432 G2 y hY.2 k
  have hr j:∑'k:K,∑'q:B.Path j k,R j k q≤3*b:=actualOldOrdinaryOriginalBlockRowReindex432 B B1 rB.equiv b hB1.1 j
  have hr' k:∑'j:J,∑'q:B.Path j k,R j k q≤3*b:=actualOldOrdinaryOriginalBlockColumnReindex432 B B1 rB.equiv b hB1.2 k
  have hq i:∑'j:J,∑'p:A.Path i j,Q i j p≤3*f:=actualOldOrdinaryOriginalBlockRowReindex432 A FA1 (fun i j=>(hA.equiv i j).trans (rFA.equiv i j)) f hFA1.1 i
  have hq' j:∑'i:I,∑'p:A.Path i j,Q i j p≤3*f:=actualOldOrdinaryOriginalBlockColumnReindex432 A FA1 (fun i j=>(hA.equiv i j).trans (rFA.equiv i j)) f hFA1.2 j
  have hq2 i:∑'j:J,∑'p:A.Path i j,Q2 i j p≤3*f2:=actualOldOrdinaryOriginalBlockRowReindex432 A FA2 (fun i j=>(hA.equiv i j).trans (rFA2.equiv i j)) f2 hFA2.1 i
  have hq2' j:∑'i:I,∑'p:A.Path i j,Q2 i j p≤3*f2:=actualOldOrdinaryOriginalBlockColumnReindex432 A FA2 (fun i j=>(hA.equiv i j).trans (rFA2.equiv i j)) f2 hFA2.2 j
  have hr2 j:∑'k:K,∑'q:B.Path j k,R2 j k q≤3*h2:=actualOldOrdinaryOriginalBlockRowReindex432 B FH2 (fun j k=>(hB.equiv j k).trans (rFH2.equiv j k)) h2 hFH2.1 j
  have hr2' k:∑'j:J,∑'q:B.Path j k,R2 j k q≤3*h2:=actualOldOrdinaryOriginalBlockColumnReindex432 B FH2 (fun j k=>(hB.equiv j k).trans (rFH2.equiv j k)) h2 hFH2.2 k
  let P i k (p:(A.mul B).Path i k):=3*(X i p.1 p.2.1*R p.1 k p.2.2)+3*(Q i p.1 p.2.1*Y p.1 k p.2.2)+C0*(Q2 i p.1 p.2.1*R2 p.1 k p.2.2)
  have hpoint i k (p:(A.mul B).Path i k) c e:G.pricedEntry i k p c e≤P i k p:=by
    have h:=actualOldOrdinaryOriginalGroupedProductPathMass432 A F FA1 FA2 B H B1 FH2 hA hB siteI siteJ siteK U readF a T ha hT rB rFA rFA2 rFH2 hEA hEF hFlatA hFlatB i p.1 k p.2.1 p.2.2 c e (hBall i p.1 k p.2.1 p.2.2)
    exact h.trans_eq (by dsimp [P,X,Y,R,Q,Q2,R2,C0];ac_rfl)
  have hrow:∑'k:K,∑'p:(A.mul B).Path i k,P i k p≤3*(3*x)*(3*b)+3*(3*f)*(3*y)+C0*(3*f2)*(3*h2):=by
    unfold P
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    calc
      _≤3*((3*x)*(3*b))+3*((3*f)*(3*y))+C0*((3*f2)*(3*h2)):=by
        exact add_le_add (add_le_add
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductRow432 A B X R (3*x) (3*b) hx hr i) 3)
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductRow432 A B Q Y (3*f) (3*y) hq hy i) 3))
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductRow432 A B Q2 R2 (3*f2) (3*h2) hq2 hr2 i) C0)
      _=_:=by ac_rfl
  have hcol:∑'i:I,∑'p:(A.mul B).Path i k,P i k p≤3*(3*x)*(3*b)+3*(3*f)*(3*y)+C0*(3*f2)*(3*h2):=by
    unfold P
    simp only [ENNReal.tsum_add,ENNReal.tsum_mul_left]
    calc
      _≤3*((3*x)*(3*b))+3*((3*f)*(3*y))+C0*((3*f2)*(3*h2)):=by
        exact add_le_add (add_le_add
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductColumn432 A B X R (3*x) (3*b) hx' hr' k) 3)
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductColumn432 A B Q Y (3*f) (3*y) hq' hy' k) 3))
          (mul_le_mul_left' (actualOldOrdinaryOriginalScalarProductColumn432 A B Q2 R2 (3*f2) (3*h2) hq2' hr2' k) C0)
      _=_:=by ac_rfl
  constructor
  · change (∑'k:K,∑'e:Fin 3,∑'p:(A.mul B).Path i k,G.pricedEntry i k p c e)≤_
    refine (ENNReal.tsum_le_tsum (fun k=>ENNReal.tsum_le_tsum (fun e=>ENNReal.tsum_le_tsum (fun p=>hpoint i k p c e)))).trans ?_
    simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Fintype.card_fin,ENNReal.tsum_mul_left]
    exact mul_le_mul_left' hrow 3
  · change (∑'i:I,∑'c:Fin 3,∑'p:(A.mul B).Path i k,G.pricedEntry i k p c e)≤_
    refine (ENNReal.tsum_le_tsum (fun i=>ENNReal.tsum_le_tsum (fun c=>ENNReal.tsum_le_tsum (fun p=>hpoint i k p c e)))).trans ?_
    simp only [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Fintype.card_fin,ENNReal.tsum_mul_left]
    exact mul_le_mul_left' hcol 3
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductCompleteMass432
