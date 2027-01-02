import ActualOldNativePhysicalWickPrimitiveAlgebra432
import ActualOldNativeHeldFiniteColorPath432
/-! Exact original nine primitive countable shape agreements on a common
single-grid held chart. The original sum/product/adjoint labels, column
restrictions, and spin blocks remain fixed. The chosen non-flat source
P1 and compression P0 are not conflated. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open ActualCountablePathReadAgreement432
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
variable {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
variable (hS:ActualCountablePathReadAgreement432 S S' agree)

def actualOldNativeAFChart432(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAF432 (n:=n) (m:=m) S z) (actualOldNativeColorAF432 (n:=n) (m:=m) S' z) agree where
  shape i j:=match i with
    | .inl _=>Equiv.refl _
    | .inr q=>(hS.adj).shape q.val j
  sameLift i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameLift q.val j p
  sameReads i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameReads q.val j p
  sameWeight i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameWeight q.val j p
  coefficient i j p hh:=by cases i with
    | inl q=>rfl
    | inr q=>exact congrArg (Complex.exp (z/2) • ·) ((hS.adj).coefficient q.val j p hh)

def actualOldNativeAGChart432(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAG432 (n:=n) (m:=m) S z) (actualOldNativeColorAG432 (n:=n) (m:=m) S' z) agree where
  shape i j:=match i with
    | .inl q=>hS.shape q.val j
    | .inr _=>Equiv.refl _
  sameLift i j p:=by cases i with
    | inl q=>exact hS.sameLift q.val j p
    | inr q=>rfl
  sameReads i j p:=by cases i with
    | inl q=>exact hS.sameReads q.val j p
    | inr q=>rfl
  sameWeight i j p:=by cases i with
    | inl q=>exact hS.sameWeight q.val j p
    | inr q=>rfl
  coefficient i j p hh:=by cases i with
    | inl q=>exact congrArg (Complex.exp (z/2) • ·) (hS.coefficient q.val j p hh)
    | inr q=>rfl

def actualOldNativeLeftChart432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.left B.left agree where
  shape i j:=h.shape (.inl i) j
  sameLift i j p:=h.sameLift (.inl i) j p
  sameReads i j p:=h.sameReads (.inl i) j p
  sameWeight i j p:=h.sameWeight (.inl i) j p
  coefficient i j p hp:=h.coefficient (.inl i) j p hp

def actualOldNativeRightChart432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.right B.right agree where
  shape i j:=h.shape (.inr i) j
  sameLift i j p:=h.sameLift (.inr i) j p
  sameReads i j p:=h.sameReads (.inr i) j p
  sameWeight i j p:=h.sameWeight (.inr i) j p
  coefficient i j p hp:=h.coefficient (.inr i) j p hp

structure ActualOldNativeWickPrimitiveChart432(A B:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)(agree:Read→Prop) where
  plus:ActualCountablePathReadAgreement432 A.Pplus B.Pplus agree
  J:ActualCountablePathReadAgreement432 A.J B.J agree
  minus:ActualCountablePathReadAgreement432 A.Pminus B.Pminus agree
  P:ActualCountablePathReadAgreement432 A.P B.P agree
  Pc:ActualCountablePathReadAgreement432 A.Pc B.Pc agree
  M0:ActualCountablePathReadAgreement432 A.M0 B.M0 agree
  Mc:ActualCountablePathReadAgreement432 A.Mc B.Mc agree
  Ep:ActualCountablePathReadAgreement432 A.Ep B.Ep agree
  Eh:ActualCountablePathReadAgreement432 A.Eh B.Eh agree

variable {B B' P0 P0' P1 P1':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {KT KT':ActualCountableColorPath ((ActualOldNativeSpinSite432 n)⊕(ActualOldNativeSpinSite432 m)) (ActualOldNativeSpinCompression432 n m) Read}

def actualOldNativeDistinctP1WickChart432
    (hB:ActualCountablePathReadAgreement432 B B' agree)
    (hP1:ActualCountablePathReadAgreement432 P1 P1' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree)
    (hKT:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualOldNativeWickPrimitiveChart432
      (actualOldNativeBuildDistinctP1Wick432 (n:=n) (m:=m) S B P0 P1 H KT z)
      (actualOldNativeBuildDistinctP1Wick432 (n:=n) (m:=m) S' B' P0' P1' H' KT' z) agree:=by
  let hLeft:=actualOldNativeLeftChart432 hKT
  let hRight:=actualOldNativeRightChart432 hKT
  let hAF:=actualOldNativeAFChart432 hS z
  let hAG:=actualOldNativeAGChart432 hS z
  let hM0:=(hB.mul hLeft).mul hAF
  exact ⟨refl _,refl _,refl _,hP1,(refl _).add (hP1.scale (-1)),hM0,(refl _).add (hM0.scale (-1)),hRight.mul hAF,((hB.mul hLeft).mul hAG).mul hH⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAFChart432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAGChart432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDistinctP1WickChart432
