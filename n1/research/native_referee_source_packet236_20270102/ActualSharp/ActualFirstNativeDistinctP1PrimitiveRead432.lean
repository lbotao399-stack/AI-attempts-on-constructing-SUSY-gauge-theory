import ActualFirstNativePrimitiveReadFixedShapeBridge432
import ActualOldNativeColorOutputGraphRead432
/-! Exact original distinct-P1 primitive read algebra, same physical
occurrences and canonical shape. Avoid elaborating all nine expanded
first KT physical fields at once; actual specialization supplies the
literal physical S,P1,H,KT certificates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
variable {I J K Read:Type}{agree:Read→Prop}
namespace ActualCountablePathReadAgreement432
def actualFirstNativePrimitiveLeft432 {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.left B.left agree where
  shape i k:=h.shape (.inl i) k
  sameLift i k p:=h.sameLift (.inl i) k p
  sameReads i k p:=h.sameReads (.inl i) k p
  sameWeight i k p:=h.sameWeight (.inl i) k p
  coefficient i k p hp:=h.coefficient (.inl i) k p hp
end ActualCountablePathReadAgreement432
theorem actualFirstNativePrimitiveFromLeft432{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    fromReadAgreement h.actualFirstNativePrimitiveLeft432=actualOldNativeLeftShape432 (fromReadAgreement h):=by
  apply actualFirstFixedShape_ext432
  rfl
theorem actualFirstNativePrimitiveFromRight432{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    fromReadAgreement h.right432=actualOldNativeRightShape432 (fromReadAgreement h):=by
  apply actualFirstFixedShape_ext432
  rfl
variable {n m:ℕ}
structure ActualFirstNativePrimitiveReadAgreement432(A B:ActualOldNativePhysicalWickPrimitiveBank432 n m Read) (agree:Read→Prop) where
  plus:ActualCountablePathReadAgreement432 A.Pplus B.Pplus agree
  J:ActualCountablePathReadAgreement432 A.J B.J agree
  minus:ActualCountablePathReadAgreement432 A.Pminus B.Pminus agree
  P:ActualCountablePathReadAgreement432 A.P B.P agree
  Pc:ActualCountablePathReadAgreement432 A.Pc B.Pc agree
  M0:ActualCountablePathReadAgreement432 A.M0 B.M0 agree
  Mc:ActualCountablePathReadAgreement432 A.Mc B.Mc agree
  Ep:ActualCountablePathReadAgreement432 A.Ep B.Ep agree
  Eh:ActualCountablePathReadAgreement432 A.Eh B.Eh agree

def ActualFirstNativePrimitiveReadAgreement432.fixedShape
    {A B:ActualOldNativePhysicalWickPrimitiveBank432 n m Read}
    (h:ActualFirstNativePrimitiveReadAgreement432 A B agree):ActualOldNativePrimitiveShape432 A B:=
  ⟨fromReadAgreement h.plus,fromReadAgreement h.J,fromReadAgreement h.minus,fromReadAgreement h.P,
    fromReadAgreement h.Pc,fromReadAgreement h.M0,fromReadAgreement h.Mc,
    fromReadAgreement h.Ep,fromReadAgreement h.Eh⟩
variable {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable (P0 P0':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
variable {P1 P1':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {KT KT':ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
variable (hS:ActualCountablePathReadAgreement432 S S' agree)
variable (hP1:ActualCountablePathReadAgreement432 P1 P1' agree)
variable (hH:ActualCountablePathReadAgreement432 H H' agree)
variable (hKT:ActualCountablePathReadAgreement432 KT KT' agree)
variable (z:ℂ)
include hS hP1 hH hKT in
def actualFirstNativeDistinctP1PrimitiveRead432:
    ActualFirstNativePrimitiveReadAgreement432
      (actualOldNativeBuildDistinctP1Wick432 S ActualCountableColorPath.one P0 P1 H KT z)
      (actualOldNativeBuildDistinctP1Wick432 S' ActualCountableColorPath.one P0' P1' H' KT' z) agree:=by
  let hB:=ActualCountablePathReadAgreement432.refl (agree:=agree)
    (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
  let hM0:=(hB.mul hKT.actualFirstNativePrimitiveLeft432).mul (actualOldNativeColorAFRead432 hS z)
  exact ⟨ActualCountablePathReadAgreement432.refl _,ActualCountablePathReadAgreement432.refl _,
    ActualCountablePathReadAgreement432.refl _,hP1,
    (ActualCountablePathReadAgreement432.refl _).add (hP1.scale (-1)),hM0,
    (ActualCountablePathReadAgreement432.refl _).add (hM0.scale (-1)),
    hKT.right432.mul (actualOldNativeColorAFRead432 hS z),
    ((hB.mul hKT.actualFirstNativePrimitiveLeft432).mul (actualOldNativeColorAGRead432 hS z)).mul hH⟩
variable [NeZero n][NeZero m]
theorem actualFirstNativeDistinctP1PrimitiveReadShape432:
    (actualFirstNativeDistinctP1PrimitiveRead432 P0 P0' hS hP1 hH hKT z).fixedShape=
      actualOldNativeDistinctP1PrimitiveShape432 (fromReadAgreement hS) (fromReadAgreement hP1)
        (fromReadAgreement hH) (fromReadAgreement hKT) z z:=by
  unfold actualFirstNativeDistinctP1PrimitiveRead432 ActualFirstNativePrimitiveReadAgreement432.fixedShape
    actualOldNativeDistinctP1PrimitiveShape432
  dsimp only
  simp only [actualFirstFromReadRefl432,actualFirstFromReadAdd432,actualFirstFromReadScale432,
    actualFirstFromReadMul432,actualFirstNativePrimitiveFromLeft432,actualFirstNativePrimitiveFromRight432,
    actualFirstFromReadAF432,actualFirstFromReadAG432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeDistinctP1PrimitiveRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeDistinctP1PrimitiveReadShape432
