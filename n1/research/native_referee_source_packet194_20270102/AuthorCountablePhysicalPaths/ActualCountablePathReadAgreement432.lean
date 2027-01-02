import ActualOccupiedCountableColourPath432

/-! Compositional exact read agreement on the existing actual
countable color-block path constructors. A matched path keeps
its complete signed read-list, lift and weight; coefficient
equality uses all retained reads, not a numerical zero test.
Primitive physical receipts are supplied by actual old sources.
No row bound or integrated law is inferred here. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {I J K Read:Type}

structure ActualCountablePathReadAgreement432
    (A B:ActualCountableColorPath I J Read)(agree:Read→Prop) where
  shape:∀i j,A.Path i j≃B.Path i j
  sameLift:∀i j p,A.lift i j p=B.lift i j (shape i j p)
  sameReads:∀i j p,A.reads i j p=B.reads i j (shape i j p)
  sameWeight:∀i j p,A.weight i j p=B.weight i j (shape i j p)
  coefficient:∀i j p,(∀e∈A.reads i j p,agree e)→
    A.coeff i j p=B.coeff i j (shape i j p)

namespace ActualCountablePathReadAgreement432
variable {agree:Read→Prop}

def refl (A:ActualCountableColorPath I J Read):ActualCountablePathReadAgreement432 A A agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient _ _ _ _:=rfl

def mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualCountablePathReadAgreement432 A A' agree)
    (hB:ActualCountablePathReadAgreement432 B B' agree):
    ActualCountablePathReadAgreement432 (A.mul B) (A'.mul B') agree where
  shape i k:=Equiv.sigmaCongrRight (fun j=>Equiv.prodCongr (hA.shape i j) (hB.shape j k))
  sameLift i k p:=by
    change A.lift i p.1 p.2.1+B.lift p.1 k p.2.2=
      A'.lift i p.1 (hA.shape i p.1 p.2.1)+B'.lift p.1 k (hB.shape p.1 k p.2.2)
    rw [hA.sameLift,hB.sameLift]
  sameReads i k p:=by
    change A.reads i p.1 p.2.1++B.reads p.1 k p.2.2=
      A'.reads i p.1 (hA.shape i p.1 p.2.1)++B'.reads p.1 k (hB.shape p.1 k p.2.2)
    rw [hA.sameReads,hB.sameReads]
  sameWeight i k p:=by
    change A.weight i p.1 p.2.1*B.weight p.1 k p.2.2=
      A'.weight i p.1 (hA.shape i p.1 p.2.1)*B'.weight p.1 k (hB.shape p.1 k p.2.2)
    rw [hA.sameWeight,hB.sameWeight]
  coefficient i k p h:=by
    change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=
      A'.coeff i p.1 (hA.shape i p.1 p.2.1)*B'.coeff p.1 k (hB.shape p.1 k p.2.2)
    rw [hA.coefficient _ _ _ (fun e he=>h e (List.mem_append.mpr (Or.inl he))),
      hB.coefficient _ _ _ (fun e he=>h e (List.mem_append.mpr (Or.inr he)))]

def add {A A' B B':ActualCountableColorPath I J Read}
    (hA:ActualCountablePathReadAgreement432 A A' agree)
    (hB:ActualCountablePathReadAgreement432 B B' agree):
    ActualCountablePathReadAgreement432 (A.add B) (A'.add B') agree where
  shape i j:=Equiv.sumCongr (hA.shape i j) (hB.shape i j)
  sameLift i j p:=by cases p with
    | inl p=>exact hA.sameLift i j p
    | inr p=>exact hB.sameLift i j p
  sameReads i j p:=by cases p with
    | inl p=>exact hA.sameReads i j p
    | inr p=>exact hB.sameReads i j p
  sameWeight i j p:=by cases p with
    | inl p=>exact hA.sameWeight i j p
    | inr p=>exact hB.sameWeight i j p
  coefficient i j p h:=by cases p with
    | inl p=>exact hA.coefficient i j p h
    | inr p=>exact hB.coefficient i j p h

def scale (z:ℂ){A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 (A.scale z) (B.scale z) agree where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads:=h.sameReads
  sameWeight:=h.sameWeight
  coefficient i j p hp:=congrArg (z • ·) (h.coefficient i j p hp)

def adj {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 A.adj B.adj agree where
  shape j i:=h.shape i j
  sameLift j i p:=congrArg Neg.neg (h.sameLift i j p)
  sameReads j i p:=congrArg List.reverse (h.sameReads i j p)
  sameWeight j i p:=h.sameWeight i j p
  coefficient j i p hp:=by
    apply congrArg Matrix.conjTranspose
    exact h.coefficient i j p (fun e he=>hp e (by simpa [ActualCountableColorPath.adj] using he))

def pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ∀k:ℕ,ActualCountablePathReadAgreement432 (A.pow k) (B.pow k) agree
  | 0=>refl _
  | k+1=>mul h (pow h k)

def series (c:ℕ→ℂ){A B:ℕ→ActualCountableColorPath I J Read}
    (h:∀k,ActualCountablePathReadAgreement432 (A k) (B k) agree):
    ActualCountablePathReadAgreement432
      (ActualCountableColorPath.series c A) (ActualCountableColorPath.series c B) agree where
  shape i j:=Equiv.sigmaCongrRight (fun k=>(h k).shape i j)
  sameLift i j p:=(h p.1).sameLift i j p.2
  sameReads i j p:=(h p.1).sameReads i j p.2
  sameWeight i j p:=(h p.1).sameWeight i j p.2
  coefficient i j p hp:=congrArg (c p.1 • ·) ((h p.1).coefficient i j p.2 hp)

end ActualCountablePathReadAgreement432
end
end Step17Source.Occupied.Marked
