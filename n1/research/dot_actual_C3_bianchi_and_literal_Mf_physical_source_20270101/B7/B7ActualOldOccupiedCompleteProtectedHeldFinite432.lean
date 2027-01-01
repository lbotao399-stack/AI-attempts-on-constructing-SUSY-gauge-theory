import B7ActualOldOccupiedCompleteProtectedScalarAverage432
import ActualFirstHeldAuthorPrimitiveBindings432

/-! Actual complete H-protected post finite source on one
fixed chart. The true full H-averaged shape is chosen BEFORE
finite keep and original gas exponent labels. No equality
to an old unsymmetrized finite truncation. Same actual
centered native author endpoint maps and scalar shape.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {M:ℕ+}{Read Chart:Type}
variable (G:Chart→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z0:Chart)
variable (id:ActualHeldPhysicalPathIdentity G z0)
variable (cut:Paper.Lattice M)
variable (keep:∀i j,Finset ((G z0).Path i j))

/-- Use actual complete H average G from the direct actual
one-Used transformed graph bank. This selection is made
from its true full structural source, not old naked D.
Numerical chart rebind uses true read/lift identity. -/
def actualOldOccupiedCompleteProtectedGraphHeld432:
    ActualHeldPathFamily Chart (Slot M) (Slot M):=
  actualPhysicalHeldFamily G z0 id
    (actualCoarseCenteredSlot cut) (actualCoarseCenteredSlot cut) keep

def actualOldOccupiedCompleteProtectedGraphHeldReads432:
    ActualPathReadRegistry432
      (actualOldOccupiedCompleteProtectedGraphHeld432 G z0 id cut keep).shape Read:=
  fun i j p=>(G z0).reads (actualCoarseCenteredSlot cut i).1
    (actualCoarseCenteredSlot cut j).1 p.val

variable (S:Chart→PathMatrix (Slot M) (Slot M))
variable (shape:∀z i j,(S z0).Path i j≃(S z).Path i j)
/-- Literal full H-averaged scalar selected rooted bank on
one structural anchor. The actual pulled scalar shape is
anchored at same original fixed per-channel keep, no new
numerical truncation. -/
def actualOldOccupiedCompleteProtectedScalarHeldShape432:
    ActualHeldPathFamily Chart (Slot M) (Slot M) where
  shape:=S z0
  coeff z i j p:=(S z).coef i j (shape z i j p)

variable (rS:∀z,ActualPathReadRegistry432 (S z) Read)
def actualOldOccupiedCompleteProtectedScalarHeldReads432:
    ActualPathReadRegistry432
      (actualOldOccupiedCompleteProtectedScalarHeldShape432 z0 S shape).shape Read:=
  rS z0

end
end Step17Source.Occupied.Marked
