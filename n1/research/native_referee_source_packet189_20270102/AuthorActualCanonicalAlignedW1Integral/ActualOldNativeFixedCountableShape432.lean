import ActualOldNativeHeldFiniteColorPath432
/-! Minimal actual fixed chronological path registry across held draws:
exact path equivalence, lift, ordered read list and weight; numerical
coefficients legitimately vary. This is weaker than old read-agreement
certificate (no coefficient equality on local reads), sufficient to
freeze literal finite keeps and numbered Wick path choices. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 XuGap.ActualGeneratedComponentIntegrated851
noncomputable section
variable {I J K Read:Type}

structure ActualOldNativeFixedCountableShape432(A B:ActualCountableColorPath I J Read) where
  shape:∀i j,A.Path i j≃B.Path i j
  sameLift:∀i j p,A.lift i j p=B.lift i j (shape i j p)
  sameReads:∀i j p,A.reads i j p=B.reads i j (shape i j p)
  sameWeight:∀i j p,A.weight i j p=B.weight i j (shape i j p)

namespace ActualOldNativeFixedCountableShape432
def refl(A:ActualCountableColorPath I J Read):ActualOldNativeFixedCountableShape432 A A where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def fromReadAgreement {A B:ActualCountableColorPath I J Read}{agree:Read→Prop}
    (h:ActualCountablePathReadAgreement432 A B agree):ActualOldNativeFixedCountableShape432 A B:=
  ⟨h.shape,h.sameLift,h.sameReads,h.sameWeight⟩

def mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')
    (hB:ActualOldNativeFixedCountableShape432 B B'):ActualOldNativeFixedCountableShape432 (A.mul B) (A'.mul B') where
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

def add {A A' B B':ActualCountableColorPath I J Read}
    (hA:ActualOldNativeFixedCountableShape432 A A')
    (hB:ActualOldNativeFixedCountableShape432 B B'):
    ActualOldNativeFixedCountableShape432 (A.add B) (A'.add B') where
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

def scale(z w:ℂ){A B:ActualCountableColorPath I J Read}(h:ActualOldNativeFixedCountableShape432 A B):
    ActualOldNativeFixedCountableShape432 (A.scale z) (B.scale w):=
  ⟨h.shape,h.sameLift,h.sameReads,h.sameWeight⟩

def adj {A B:ActualCountableColorPath I J Read}(h:ActualOldNativeFixedCountableShape432 A B):
    ActualOldNativeFixedCountableShape432 A.adj B.adj where
  shape j i:=h.shape i j
  sameLift j i p:=congrArg Neg.neg (h.sameLift i j p)
  sameReads j i p:=congrArg List.reverse (h.sameReads i j p)
  sameWeight j i p:=h.sameWeight i j p

def pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}(h:ActualOldNativeFixedCountableShape432 A B):
    ∀k:ℕ,ActualOldNativeFixedCountableShape432 (A.pow k) (B.pow k)
  | 0=>refl _
  | k+1=>mul h (pow h k)

def series (c d:ℕ→ℂ){A B:ℕ→ActualCountableColorPath I J Read}
    (h:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k)):
    ActualOldNativeFixedCountableShape432 (ActualCountableColorPath.series c A) (ActualCountableColorPath.series d B) where
  shape i j:=Equiv.sigmaCongrRight (fun k=>(h k).shape i j)
  sameLift i j p:=(h p.1).sameLift i j p.2
  sameReads i j p:=(h p.1).sameReads i j p.2
  sameWeight i j p:=(h p.1).sameWeight i j p.2

end ActualOldNativeFixedCountableShape432

variable {Z Q R:Type}(A:ActualCountableColorPath I J Read)
variable (B:Z→ActualCountableColorPath I J Read)(h:∀z,ActualOldNativeFixedCountableShape432 A (B z))
variable (F:∀i j,Finset (A.Path i j))(f:Q≃I×Fin 3)(g:R≃J×Fin 3)

def actualOldNativeHeldFixedShapePath432:ActualOldNativeHeldPathFamily432 Z Q R where
  shape:=actualFinitePathReindex432 (actualFiniteColorPathMatrix432 A F) f g
  coeff z i j p:=(B z).coeff (f i).1 (g j).1 ((h z).shape (f i).1 (g j).1 p.1) (f i).2 (g j).2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeFixedCountableShape432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldNativeFixedCountableShape432.series
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldFixedShapePath432
