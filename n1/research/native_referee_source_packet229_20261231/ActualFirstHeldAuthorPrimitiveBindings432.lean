import ActualFirstSelectedHeldWickSource432

/-! The actual centered physical path matrices are read at literal
author raw/retained slot indices, not at a newly relabeled raw
Grassmann polynomial. The coordinate translation moves AP cuts and
path reads with the fields; final author exterior order remains.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}{Read:Type}

def actualFineCenteredSlot (L:ℕ)(cut:Paper.Lattice N)(i:Slot N):SpinSite N×Fin 3:=
  let p:=actualSpinSlotSplit N i
  ((actualCenteredFineCoord N L cut p.1.1,p.1.2),p.2)

def actualCoarseCenteredSlot (cut:Paper.Lattice M)(i:Slot M):SpinSite M×Fin 3:=
  let p:=actualSpinSlotSplit M i
  ((actualCenteredCoarseCoord M cut p.1.1,p.1.2),p.2)

/-- Resolve actual centered physical paths to the ORIGINAL full
author Slot bank. Both actual source/target coordinate maps applied
before resolving the numerical term. The existing canonical input
branch orientation therefore stays exact. -/
def actualResolvedPhysicalFinite {I J:Type}{A B:Type}
    (P:ActualCountableColorPath I J Read)
    (src:A→I×Fin 3)(dst:B→J×Fin 3)
    (keep:∀i j,Finset (P.Path i j)):PathMatrix A B where
  Path i j:=keep (src i).1 (dst j).1
  finite _ _:=inferInstance
  coef i j p:=P.coeff _ _ p.val (src i).2 (dst j).2
  weight i j p:=P.weight _ _ p.val
  weight_nonneg i j p:=P.weight_nonneg _ _ p.val

/-- Path identity on the same fixed held selection: actual lift,
complete declared reads and weights preserved. Equality of path
type cardinality alone is insufficient. -/
structure ActualHeldPhysicalPathIdentity {Z I J:Type}
    (P:Z→ActualCountableColorPath I J Read)(z0:Z) where
  shape:∀z i j,(P z0).Path i j≃(P z).Path i j
  lift:∀z i j p,(P z).lift i j (shape z i j p)=(P z0).lift i j p
  reads:∀z i j p,(P z).reads i j (shape z i j p)=(P z0).reads i j p
  weight:∀z i j p,(P z).weight i j (shape z i j p)=(P z0).weight i j p

/-- Actual held family from a physical countable path bank with
common structural label shape. Numerical z only changes its true
held field evaluation, not the selected finite paths or weights.
The actual first source path identity is reflexive in every field
provided the literal branch/query declarations are fixed. -/
def actualPhysicalHeldFamily {Z I J A B:Type}
    (P:Z→ActualCountableColorPath I J Read)(z0:Z)
    (id:ActualHeldPhysicalPathIdentity P z0)
    (src:A→I×Fin 3)(dst:B→J×Fin 3)
    (keep:∀i j,Finset ((P z0).Path i j)):
    ActualHeldPathFamily Z A B where
  shape:=actualResolvedPhysicalFinite (P z0) src dst keep
  coeff z i j p:=(P z).coeff _ _
    (id.shape z (src i).1 (dst j).1 p.val) (src i).2 (dst j).2

end Step17Source.Occupied.Marked
