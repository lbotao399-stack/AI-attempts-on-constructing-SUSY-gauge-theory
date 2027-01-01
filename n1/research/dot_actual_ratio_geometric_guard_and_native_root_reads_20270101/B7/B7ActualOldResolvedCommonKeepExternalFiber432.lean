import B7ActualOldResolvedOpenPairExternalFiber432
import B7ActualOldHistorySymSharpWickExternalFiber432

/-! Rebind the common geometric finite primitive to the SAME
existing actual finite-color path source by literal label
equivalence. Endpoint native reindex is the original centered
physical site/spin/color equivalence. No new selected keep
coefficient, and no assertion for an arbitrary unsaturated keep.
Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 Step17Source.Occupied.HardTwo
noncomputable section
namespace ActualOldResolvedExternalFiber432
variable {I J X Y X' Y' Read:Type}
def changeGeometry {A:ActualOldResolvedPath432 I J Read}{l:I→X}{m:J→Y}
    (a:ActualOldResolvedExternalFiber432 A l m)(l':I→X')(m':J→Y')
    (hl:∀i i',l' i=l' i'→l i=l i')(hm:∀j j',m' j=m' j'→m j=m j'):
    ActualOldResolvedExternalFiber432 A l' m' where
  shape i i' j j' hi hj:=a.shape i i' j j' (hl i i' hi) (hm j j' hj)
  sameRead i i' j j' hi hj p:=a.sameRead i i' j j' (hl i i' hi) (hm j j' hj) p
  sameWeight i i' j j' hi hj p:=a.sameWeight i i' j j' (hl i i' hi) (hm j j' hj) p

def transport {A B:ActualOldResolvedPath432 I J Read}{l:I→X}{m:J→Y}
    (a:ActualOldResolvedExternalFiber432 A l m)
    (e:∀i j,A.bank.Path i j≃B.bank.Path i j)
    (hr:∀i j p,A.reads i j p=B.reads i j (e i j p))
    (hw:∀i j p,A.bank.weight i j p=B.bank.weight i j (e i j p)):
    ActualOldResolvedExternalFiber432 B l m where
  shape i i' j j' hi hj:=(e i j).symm.trans
    ((a.shape i i' j j' hi hj).trans (e i' j'))
  sameRead i i' j j' hi hj p:=by
    have h:=a.sameRead i i' j j' hi hj ((e i j).symm p)
    rw [hr,hr] at h
    simpa using h
  sameWeight i i' j j' hi hj p:=by
    have h:=a.sameWeight i i' j j' hi hj ((e i j).symm p)
    rw [hw,hw] at h
    simpa using h

def reindex {K Q:Type}{A:ActualOldResolvedPath432 I J Read}{l:I→X}{m:J→Y}
    (a:ActualOldResolvedExternalFiber432 A l m)(f:K≃I)(g:Q≃J):
    ActualOldResolvedExternalFiber432
      ⟨actualFinitePathReindex432 A.bank f g,actualFinitePathReindexReads432 A.reads f g⟩
      (l∘f) (m∘g) where
  shape i i' j j' hi hj:=a.shape (f i) (f i') (g j) (g j') hi hj
  sameRead i i' j j' hi hj p:=a.sameRead (f i) (f i') (g j) (g j') hi hj p
  sameWeight i i' j j' hi hj p:=a.sameWeight (f i) (f i') (g j) (g j') hi hj p
end ActualOldResolvedExternalFiber432

variable {I J X Y Read:Type}
variable (A:ActualCountableColorPath I J Read)(l:I→X)(m:J→Y)
variable (a:ActualOldColorPathExternalFiber432 A l m)
variable (rootL:X→I)(rootR:Y→J)
variable (hL:∀x,l (rootL x)=x)(hR:∀y,m (rootR y)=y)
variable (K:∀x y,Finset (A.Path (rootL x) (rootR y)))
local notation "F"=>ActualOldResolvedExternalFiber432
local notation "bank"=>actualOldCommonTensorPathMatrix432 A l m a rootL rootR hL hR K
local notation "reads"=>actualOldCommonTensorPathReads432 A l m a rootL rootR hL hR K
local notation "keep"=>actualOldCommonTensorSourceKeep432 A l m a rootL rootR hL hR K

def actualOldCommonTensorResolvedExternal432:
    F ⟨bank,reads⟩ (l∘Prod.fst) (m∘Prod.fst) where
  shape i i' j j' hi hj:=Equiv.cast (by
    change (K (l i.1) (m j.1) : Type)=(K (l i'.1) (m j'.1):Type)
    change l i.1=l i'.1 at hi
    change m j.1=m j'.1 at hj
    rw [hi,hj])
  sameRead i i' j j' hi hj p:=by
    change l i.1=l i'.1 at hi
    change m j.1=m j'.1 at hj
    simp only [actualOldCommonTensorPathReads432]
    subst_vars
    cases hi; cases hj; rfl
  sameWeight i i' j j' hi hj p:=by
    change l i.1=l i'.1 at hi
    change m j.1=m j'.1 at hj
    simp only [actualOldCommonTensorPathMatrix432]
    subst_vars
    cases hi; cases hj; rfl

/-- Literal original finite color bank, not the auxiliary
canonical geometry carrier. -/
def actualOldFiniteColorCommonKeepExternal432:
    F ⟨actualFiniteColorPathMatrix432 A keep,actualFiniteColorPathReads432 A keep⟩
      (l∘Prod.fst) (m∘Prod.fst):=
  (actualOldCommonTensorResolvedExternal432 A l m a rootL rootR hL hR K).transport
    (fun i j=>actualOldTensorGeometryKeepEquiv432 A l m a rootL rootR hL hR K i.1 j.1)
    (actualOldCommonTensorPathRead432 A l m a rootL rootR hL hR K)
    (actualOldCommonTensorPathWeight432 A l m a rootL rootR hL hR K)

def actualOldResolvedColorCommonKeepExternal432 {I' J':Type}(f:I'≃I×Fin 3)(g:J'≃J×Fin 3):
    F (actualOldResolvedColorPath432 A keep f g)
      ((l∘Prod.fst)∘f) ((m∘Prod.fst)∘g):=
  (actualOldFiniteColorCommonKeepExternal432 A l m a rootL rootR hL hR K).reindex f g

end
end Step17Source.Occupied.Marked
