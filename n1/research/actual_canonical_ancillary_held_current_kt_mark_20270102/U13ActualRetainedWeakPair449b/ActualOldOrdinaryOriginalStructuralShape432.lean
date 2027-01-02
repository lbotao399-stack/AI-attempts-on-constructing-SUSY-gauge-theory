import ActualOldOrdinaryOriginalGroupedProduct432
/-! Exact original path-shape maps by constructor, retaining lift,
numerical read labels and positive weights. This avoids reducing an
entire nested countable product type by giant definitional equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
set_option maxHeartbeats 1200000
variable {I J K Read:Type}
structure ActualOldOrdinaryOriginalShape432(A B:ActualCountableColorPath I J Read) where
  equiv:∀i j,A.Path i j≃B.Path i j
  lift_eq:∀i j p,A.lift i j p=B.lift i j (equiv i j p)
  reads_eq:∀i j p,A.reads i j p=B.reads i j (equiv i j p)
  weight_eq:∀i j p,A.weight i j p=B.weight i j (equiv i j p)
namespace ActualOldOrdinaryOriginalShape432

def refl (A:ActualCountableColorPath I J Read):ActualOldOrdinaryOriginalShape432 A A where
  equiv _ _:=Equiv.refl _
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  weight_eq _ _ _:=rfl

def scale {A B:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalShape432 A B)(a b:ℂ):
    ActualOldOrdinaryOriginalShape432 (A.scale a) (B.scale b) where
  equiv:=h.equiv
  lift_eq:=h.lift_eq
  reads_eq:=h.reads_eq
  weight_eq:=h.weight_eq

def add {A A' B B':ActualCountableColorPath I J Read}(hA:ActualOldOrdinaryOriginalShape432 A A')(hB:ActualOldOrdinaryOriginalShape432 B B'):
    ActualOldOrdinaryOriginalShape432 (A.add B) (A'.add B') where
  equiv i j:=Equiv.sumCongr (hA.equiv i j) (hB.equiv i j)
  lift_eq i j p:=by cases p with | inl p=>exact hA.lift_eq i j p | inr p=>exact hB.lift_eq i j p
  reads_eq i j p:=by cases p with | inl p=>exact hA.reads_eq i j p | inr p=>exact hB.reads_eq i j p
  weight_eq i j p:=by cases p with | inl p=>exact hA.weight_eq i j p | inr p=>exact hB.weight_eq i j p

def mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    (hA:ActualOldOrdinaryOriginalShape432 A A')(hB:ActualOldOrdinaryOriginalShape432 B B'):
    ActualOldOrdinaryOriginalShape432 (A.mul B) (A'.mul B') where
  equiv i k:=actualOldOrdinaryOriginalProductShape432 A A' B B' hA.equiv hB.equiv i k
  lift_eq i k p:=by
    change A.lift i p.1 p.2.1+B.lift p.1 k p.2.2=A'.lift i p.1 (hA.equiv i p.1 p.2.1)+B'.lift p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.lift_eq,hB.lift_eq]
  reads_eq i k p:=by
    change A.reads i p.1 p.2.1++B.reads p.1 k p.2.2=A'.reads i p.1 (hA.equiv i p.1 p.2.1)++B'.reads p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.reads_eq,hB.reads_eq]
  weight_eq i k p:=by
    change A.weight i p.1 p.2.1*B.weight p.1 k p.2.2=A'.weight i p.1 (hA.equiv i p.1 p.2.1)*B'.weight p.1 k (hB.equiv p.1 k p.2.2)
    rw [hA.weight_eq,hB.weight_eq]

def adj {A B:ActualCountableColorPath I J Read}(h:ActualOldOrdinaryOriginalShape432 A B):
    ActualOldOrdinaryOriginalShape432 A.adj B.adj where
  equiv i j:=h.equiv j i
  lift_eq i j p:=by change -A.lift j i p= -B.lift j i (h.equiv j i p);rw [h.lift_eq]
  reads_eq i j p:=by change (A.reads j i p).reverse=(B.reads j i (h.equiv j i p)).reverse;rw [h.reads_eq]
  weight_eq i j p:=h.weight_eq j i p

def pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}(h:ActualOldOrdinaryOriginalShape432 A B):
    (k:ℕ)→ActualOldOrdinaryOriginalShape432 (A.pow k) (B.pow k)
  | 0=>refl ActualCountableColorPath.one
  | k+1=>mul h (pow h k)

def series {A B:ℕ→ActualCountableColorPath I J Read}(h:∀k,ActualOldOrdinaryOriginalShape432 (A k) (B k))(a b:ℕ→ℂ):
    ActualOldOrdinaryOriginalShape432 (ActualCountableColorPath.series a A) (ActualCountableColorPath.series b B) where
  equiv i j:=Equiv.sigmaCongrRight (fun k=>(h k).equiv i j)
  lift_eq i j p:= (h p.1).lift_eq i j p.2
  reads_eq i j p:= (h p.1).reads_eq i j p.2
  weight_eq i j p:= (h p.1).weight_eq i j p.2
end ActualOldOrdinaryOriginalShape432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.refl
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.scale
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.add
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.mul
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.adj
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.pow
#print axioms Step17Source.Occupied.Marked.ActualOldOrdinaryOriginalShape432.series
