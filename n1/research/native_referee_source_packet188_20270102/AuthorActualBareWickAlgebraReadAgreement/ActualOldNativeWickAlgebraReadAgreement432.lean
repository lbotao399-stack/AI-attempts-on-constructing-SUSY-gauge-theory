import ActualOldNativeCompressionReadAgreement432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
namespace ActualCountablePathReadAgreement432
variable {I J K:Type}
def rows {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualCountablePathReadAgreement432 A A' agree)
    (hB:ActualCountablePathReadAgreement432 B B' agree):
    ActualCountablePathReadAgreement432 (A.row B) (A'.row B') agree where
  shape i j:=match i with | .inl q=>hA.shape q j | .inr q=>hB.shape q j
  sameLift i j p:=by cases i with | inl q=>exact hA.sameLift q j p | inr q=>exact hB.sameLift q j p
  sameReads i j p:=by cases i with | inl q=>exact hA.sameReads q j p | inr q=>exact hB.sameReads q j p
  sameWeight i j p:=by cases i with | inl q=>exact hA.sameWeight q j p | inr q=>exact hB.sameWeight q j p
  coefficient i j p hp:=by cases i with | inl q=>exact hA.coefficient q j p hp | inr q=>exact hB.coefficient q j p hp
def left {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.left B.left agree:=
  ⟨fun i j=>h.shape (.inl i) j,fun i j p=>h.sameLift (.inl i) j p,
    fun i j p=>h.sameReads (.inl i) j p,fun i j p=>h.sameWeight (.inl i) j p,
    fun i j p hp=>h.coefficient (.inl i) j p hp⟩
def right {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.right B.right agree:=
  ⟨fun i j=>h.shape (.inr i) j,fun i j p=>h.sameLift (.inr i) j p,
    fun i j p=>h.sameReads (.inr i) j p,fun i j p=>h.sameWeight (.inr i) j p,
    fun i j p hp=>h.coefficient (.inr i) j p hp⟩
end ActualCountablePathReadAgreement432

variable {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
def actualOldNativeAFReadAgreement432(hS:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAF432 S z) (actualOldNativeColorAF432 S' z) agree where
  shape i j:=match i with | .inl _=>Equiv.refl _ | .inr q=>(hS.adj).shape q.val j
  sameLift i j p:=by cases i with | inl _=>rfl | inr q=>exact (hS.adj).sameLift q.val j p
  sameReads i j p:=by cases i with | inl _=>rfl | inr q=>exact (hS.adj).sameReads q.val j p
  sameWeight i j p:=by cases i with | inl _=>rfl | inr q=>exact (hS.adj).sameWeight q.val j p
  coefficient i j p hp:=by
    cases i with
    | inl _=>rfl
    | inr q=>exact congrArg (Complex.exp (z/2) • ·) ((hS.adj).coefficient q.val j p hp)

def actualOldNativeAGReadAgreement432(hS:ActualCountablePathReadAgreement432 S S' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAG432 S z) (actualOldNativeColorAG432 S' z) agree where
  shape i j:=match i with | .inl q=>hS.shape q.val j | .inr _=>Equiv.refl _
  sameLift i j p:=by cases i with | inl q=>exact hS.sameLift q.val j p | inr _=>rfl
  sameReads i j p:=by cases i with | inl q=>exact hS.sameReads q.val j p | inr _=>rfl
  sameWeight i j p:=by cases i with | inl q=>exact hS.sameWeight q.val j p | inr _=>rfl
  coefficient i j p hp:=by
    cases i with
    | inl q=>exact congrArg (Complex.exp (z/2) • ·) (hS.coefficient q.val j p hp)
    | inr _=>rfl

open ActualCountablePathReadAgreement432
variable {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {A A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}

def actualOldNativeGramReadAgreement432(hS:ActualCountablePathReadAgreement432 S S' agree)
    (hP:ActualCountablePathReadAgreement432 P P' agree)(hB:ActualCountablePathReadAgreement432 B B' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorGram432 S P B H z) (actualOldNativeColorGram432 S' P' B' H' z) agree:=
  let hRF:=(actualOldNativeAFReadAgreement432 hS z).mul hB
  let hRFsharp:=((actualOldNativeAFReadAgreement432 hS (star z)).mul hB).adj
  let hRG:=actualOldNativeAGReadAgreement432 hS z
  let hRGsharp:=(actualOldNativeAGReadAgreement432 hS (star z)).adj
  let hHc:=(refl _).add (hH.scale (-1))
  ((hRF.mul hP).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)

def actualOldNativeCompressionProductReadAgreement432(hS:ActualCountablePathReadAgreement432 S S' agree)
    (hP:ActualCountablePathReadAgreement432 P P' agree)(hB:ActualCountablePathReadAgreement432 B B' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree)(hA:ActualCountablePathReadAgreement432 A A' agree)
    (z ζ:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualOldNativeCompressionProduct432 S' P' B' H' z ζ A') agree:=
  ((actualOldNativeGramReadAgreement432 hS hP hB hH z).add ((refl _).scale (-ζ))).mul hA
def actualOldNativeKTReadAgreement432(hS:ActualCountablePathReadAgreement432 S S' agree)
    (hP:ActualCountablePathReadAgreement432 P P' agree)(hB:ActualCountablePathReadAgreement432 B B' agree)
    (hH:ActualCountablePathReadAgreement432 H H' agree)(hA:ActualCountablePathReadAgreement432 A A' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorKT432 S P B H A z)
      (actualOldNativeColorKT432 S' P' B' H' A' z) agree:=
  rows ((hP.mul ((actualOldNativeAFReadAgreement432 hS (star z)).mul hB).adj).mul hA)
    ((((refl _).add (hH.scale (-1))).mul (actualOldNativeAGReadAgreement432 hS (star z)).adj).mul hA)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAFReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeKTReadAgreement432
