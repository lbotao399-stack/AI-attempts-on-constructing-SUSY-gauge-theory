import ActualOccupiedCountableColourPath432
import ActualStationaryGraphHav432

/-! Literal external-spin path geometry. Numerical coefficient is
NOT preserved by varying external spin. This is the actual shape,
ordered reads, lift, and weight, used before coordinate resolution.
Full actual intermediate spin labels remain fixed. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {I J K X Y Z Read:Type}

structure ActualOldColorPathExternalFiber432
    (A:ActualCountableColorPath I J Read)(left:I→X)(right:J→Y) where
  shape:∀i i' j j',left i=left i'→right j=right j'→A.Path i j≃A.Path i' j'
  sameRead:∀i i' j j' hi hj p,
    A.reads i j p=A.reads i' j' (shape i i' j j' hi hj p)
  sameLift:∀i i' j j' hi hj p,
    A.lift i j p=A.lift i' j' (shape i i' j j' hi hj p)
  sameWeight:∀i i' j j' hi hj p,
    A.weight i j p=A.weight i' j' (shape i i' j j' hi hj p)

namespace ActualOldColorPathExternalFiber432
variable {A B:ActualCountableColorPath I J Read}
variable {l:I→X}{m:J→Y}

def add (a:ActualOldColorPathExternalFiber432 A l m)
    (b:ActualOldColorPathExternalFiber432 B l m):
    ActualOldColorPathExternalFiber432 (A.add B) l m where
  shape i i' j j' hi hj:=Equiv.sumCongr (a.shape i i' j j' hi hj)
    (b.shape i i' j j' hi hj)
  sameRead i i' j j' hi hj p:=by
    cases p with
    | inl p=>exact a.sameRead i i' j j' hi hj p
    | inr p=>exact b.sameRead i i' j j' hi hj p
  sameLift i i' j j' hi hj p:=by
    cases p with
    | inl p=>exact a.sameLift i i' j j' hi hj p
    | inr p=>exact b.sameLift i i' j j' hi hj p
  sameWeight i i' j j' hi hj p:=by
    cases p with
    | inl p=>exact a.sameWeight i i' j j' hi hj p
    | inr p=>exact b.sameWeight i i' j j' hi hj p

def scale (a:ActualOldColorPathExternalFiber432 A l m)(c:ℂ):
    ActualOldColorPathExternalFiber432 (A.scale c) l m :=
  ⟨a.shape,a.sameRead,a.sameLift,a.sameWeight⟩

def adj (a:ActualOldColorPathExternalFiber432 A l m):
    ActualOldColorPathExternalFiber432 A.adj m l where
  shape i i' j j' hi hj:=a.shape j j' i i' hj hi
  sameRead i i' j j' hi hj p:=congrArg List.reverse (a.sameRead j j' i i' hj hi p)
  sameLift i i' j j' hi hj p:=congrArg Neg.neg (a.sameLift j j' i i' hj hi p)
  sameWeight i i' j j' hi hj p:=a.sameWeight j j' i i' hj hi p

/-- Hold the actual intermediate full site/spin index fixed,
not its site alone. The path-labeled product is not an
independently sampled product of any external coordinate. -/
def mul {B:ActualCountableColorPath J K Read}{n:K→Z}
    (a:ActualOldColorPathExternalFiber432 A l m)
    (b:ActualOldColorPathExternalFiber432 B m n):
    ActualOldColorPathExternalFiber432 (A.mul B) l n where
  shape i i' k k' hi hk:=Equiv.sigmaCongrRight fun j=>
    Equiv.prodCongr (a.shape i i' j j hi rfl) (b.shape j j k k' rfl hk)
  sameRead i i' k k' hi hk p:=by
    rcases p with ⟨j,p,q⟩
    exact congrArg₂ List.append (a.sameRead i i' j j hi rfl p)
      (b.sameRead j j k k' rfl hk q)
  sameLift i i' k k' hi hk p:=by
    rcases p with ⟨j,p,q⟩
    exact congrArg₂ HAdd.hAdd (a.sameLift i i' j j hi rfl p)
      (b.sameLift j j k k' rfl hk q)
  sameWeight i i' k k' hi hk p:=by
    rcases p with ⟨j,p,q⟩
    exact congrArg₂ HMul.hMul (a.sameWeight i i' j j hi rfl p)
      (b.sameWeight j j k k' rfl hk q)

def one (l:I→X)[DecidableEq I]:
    ActualOldColorPathExternalFiber432
      (ActualCountableColorPath.one : ActualCountableColorPath I I Read) l l where
  shape _ _ _ _ _ _:=Equiv.refl Unit
  sameRead _ _ _ _ _ _ _:=rfl
  sameLift _ _ _ _ _ _ _:=rfl
  sameWeight _ _ _ _ _ _ _:=rfl

def zero (l:I→X)(m:J→Y):
    ActualOldColorPathExternalFiber432
      (ActualCountableColorPath.zero : ActualCountableColorPath I J Read) l m where
  shape _ _ _ _ _ _:=Equiv.refl Empty
  sameRead _ _ _ _ _ _ p:=Empty.elim p
  sameLift _ _ _ _ _ _ p:=Empty.elim p
  sameWeight _ _ _ _ _ _ p:=Empty.elim p

def pow {A:ActualCountableColorPath I I Read}[DecidableEq I]
    (a:ActualOldColorPathExternalFiber432 A l l):
    ∀k,ActualOldColorPathExternalFiber432 (A.pow k) l l
  | 0=>one l
  | k+1=>a.mul (pow a k)

def series (c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)
    (a:∀k,ActualOldColorPathExternalFiber432 (A k) l m):
    ActualOldColorPathExternalFiber432 (ActualCountableColorPath.series c A) l m where
  shape i i' j j' hi hj:=Equiv.sigmaCongrRight fun k=>(a k).shape i i' j j' hi hj
  sameRead i i' j j' hi hj p:=by
    rcases p with ⟨k,p⟩
    exact (a k).sameRead i i' j j' hi hj p
  sameLift i i' j j' hi hj p:=by
    rcases p with ⟨k,p⟩
    exact (a k).sameLift i i' j j' hi hj p
  sameWeight i i' j j' hi hj p:=by
    rcases p with ⟨k,p⟩
    exact (a k).sameWeight i i' j j' hi hj p

end ActualOldColorPathExternalFiber432

variable {N:ℕ+}

/-- Crucial direct supplier: arbitrary given stationary Key
may depend on its full spin endpoint, but the literal physical
push sums its two old spin endpoints as PATH LABELS. New
external spin is absent from label/reads/lift/weight. -/
def actualOldStationarySpinSpatialPushExternal432
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldColorPathExternalFiber432 (actualStationarySpinSpatialPush h t A)
      Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,s⟩
    rcases i' with ⟨x',s'⟩
    rcases j with ⟨y,u⟩
    rcases j' with ⟨y',u'⟩
    change x=x' at hi
    change y=y' at hj
    subst x'; subst y'
    rfl

end
end Step17Source.Occupied.Marked
