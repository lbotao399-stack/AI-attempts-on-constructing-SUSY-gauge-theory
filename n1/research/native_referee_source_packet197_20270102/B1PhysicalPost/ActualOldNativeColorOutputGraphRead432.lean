import ActualOldNativePhysicalWickPrimitiveAlgebra432
import ActualCountablePathReadAgreement432
namespace Step17Source.Occupied.Marked
open ActualCountablePathReadAgreement432
noncomputable section
variable {n m:ℕ}{Read:Type}
namespace ActualCountablePathReadAgreement432
variable {I J K:Type}{agree:Read→Prop}
def right432 {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.right B.right agree where
  shape j k:=h.shape (.inr j) k
  sameLift j k p:=h.sameLift (.inr j) k p
  sameReads j k p:=h.sameReads (.inr j) k p
  sameWeight j k p:=h.sameWeight (.inr j) k p
  coefficient j k p hp:=h.coefficient (.inr j) k p hp
end ActualCountablePathReadAgreement432

def actualOldNativeColorAGRead432
    {S T:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {agree:Read→Prop}(h:ActualCountablePathReadAgreement432 S T agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAG432 S z) (actualOldNativeColorAG432 T z) agree where
  shape i j:=match i with
    | .inl p=>h.shape p.val j
    | .inr _=>Equiv.refl _
  sameLift i j p:=by cases i with
    | inl q=>exact h.sameLift q.val j p
    | inr q=>rfl
  sameReads i j p:=by cases i with
    | inl q=>exact h.sameReads q.val j p
    | inr q=>rfl
  sameWeight i j p:=by cases i with
    | inl q=>exact h.sameWeight q.val j p
    | inr q=>rfl
  coefficient i j p hp:=by cases i with
    | inl q=>exact congrArg (Complex.exp (z/2) • ·) (h.coefficient q.val j p hp)
    | inr q=>rfl

def actualOldNativeColorStationaryC432
    (G H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read):
    ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read:=
  ((ActualCountableColorPath.one.add (H.scale (-1))).mul G).mul H

def actualOldNativeColorOutputGraph432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (H Cout:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (KT:ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m)
      (ActualOldNativeSpinCompression432 n m) Read)(z:ℂ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read:=
  (((KT.right.mul (actualOldNativeColorAG432 S z)).mul H).scale (-1)).add (Cout.scale (-1))

def actualOldNativeColorStationaryCRead432
    {G G' H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {agree:Read→Prop}(hG:ActualCountablePathReadAgreement432 G G' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree):
    ActualCountablePathReadAgreement432 (actualOldNativeColorStationaryC432 G H)
      (actualOldNativeColorStationaryC432 G' H') agree:=
  (((refl _).add (hH.scale (-1))).mul hG).mul hH

def actualOldNativeColorOutputGraphRead432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {H H' C C':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {KT KT':ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m)
      (ActualOldNativeSpinCompression432 n m) Read}
    {agree:Read→Prop}(hS:ActualCountablePathReadAgreement432 S S' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree)(hC:ActualCountablePathReadAgreement432 C C' agree)
    (hKT:ActualCountablePathReadAgreement432 KT KT' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorOutputGraph432 S H C KT z)
      (actualOldNativeColorOutputGraph432 S' H' C' KT' z) agree:=
  (((hKT.right432.mul (actualOldNativeColorAGRead432 hS z)).mul hH).scale (-1)).add (hC.scale (-1))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorAGRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorStationaryCRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorOutputGraphRead432
