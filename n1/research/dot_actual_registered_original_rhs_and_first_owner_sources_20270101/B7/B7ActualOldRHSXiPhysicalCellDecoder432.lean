import B7ActualOldRHSXiRectangularSubdivision432
import ActualOldRHSRepairReferenceBorel432
import OriginalActualNativeOwnerFineCount851
import OriginalActualRepairLocalNet851

/-! Literal geometric rectangle roster into actual physical
rank0..4 repair cell/closure/face and transported finite
frame net. The original p944 geometric completeness proofs
remain source math (not native replay). No arbitrary new
cell complex or independent fit table. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairInstructionOrbit851
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : NeZero (2*n):=⟨by have hn:=NeZero.ne n;omega⟩
local notation "Rect"=>ActualOldRHSRectangle432 n
local notation "Psite"=>XuGap.ActualFiniteSU2OverlapU01.Site n
local notation "Link"=>XuGap.ActualFiniteSU2OverlapU01.Link n
local notation "SU2"=>XuGap.ActualFiniteSU2OverlapU01.SU2
open XuGap.ActualFiniteSU2OverlapU01 (coord advance)

def actualOldRHSPhysicalSite432(x:Psite):Site n:=fun i=>(coord x i).val

def actualOldRHSPhysicalLinkMid432(e:Link):Site (2*n):=
  fun i=>(2*(coord e.1 i).val+(if i=e.2 then 1 else 0):ℕ)

def actualOldRHSPhysicalFaceMid432(x:Psite)(j i:Fin 4):Site (2*n):=
  fun a=>(2*(coord x a).val+(if a=j then 1 else 0)+(if a=i then 1 else 0):ℕ)

def actualOldRHSPhysicalClosure432(P:Rect):Finset Link:=
  Finset.univ.filter fun e=>
    actualOldRHSRectInside432 P (actualOldRHSPhysicalSite432 e.1)∧
    actualOldRHSRectInside432 P (actualOldRHSPhysicalSite432 (advance e.1 e.2))

variable (H C0:ℕ)(χ:Site n→ℕ)(rank:Finset ℕ→ℕ)
local notation "Cells"=>actualOldRHSPhysicalCells432 H χ rank C0
local notation "Cell"=>↥Cells

/-- Geometric source: every point needed for the physical
cell/face reader has the unique actual relative-interior
piece, and actual closed cells conform. Keep the literal
computed cell roster in these receipts. -/
structure ActualOldRHSCellGeometryReceipt432 where
  nonempty:Cells.Nonempty
  mid:∀e:Link,∃!P:Cell,actualOldRHSRectRelativeInside432 P.val (actualOldRHSPhysicalLinkMid432 e)
  face:∀x:Psite,∀i j:Fin 4,i≠j→
    ∃!P:Cell,actualOldRHSRectRelativeInside432 P.val (actualOldRHSPhysicalFaceMid432 x i j)
  ownsMem:∀e P,actualOldRHSRectRelativeInside432 (P:Cell).val (actualOldRHSPhysicalLinkMid432 e)→
    e∈actualOldRHSPhysicalClosure432 P.val
  lower:∀P Q:Cell,∀e:Link,e∈actualOldRHSPhysicalClosure432 P.val→
    actualOldRHSRectRelativeInside432 Q.val (actualOldRHSPhysicalLinkMid432 e)→
    actualOldRHSPhysicalClosure432 Q.val⊆actualOldRHSPhysicalClosure432 P.val
  faceWhole:∀x:Psite,∀j i:Fin 4,∀P:Cell,j≠i→
    actualOldRHSRectRelativeInside432 P.val (actualOldRHSPhysicalFaceMid432 x j i)→
      (x,j)∈actualOldRHSPhysicalClosure432 P.val∧
      (advance x j,i)∈actualOldRHSPhysicalClosure432 P.val∧
      (advance x i,j)∈actualOldRHSPhysicalClosure432 P.val∧
      (x,i)∈actualOldRHSPhysicalClosure432 P.val
  rankLower:∀P Q:Cell,∀e:Link,e∈actualOldRHSPhysicalClosure432 P.val→
    actualOldRHSRectRelativeInside432 Q.val (actualOldRHSPhysicalLinkMid432 e)→
    P≠Q→actualOldRHSRectRank432 Q.val<actualOldRHSRectRank432 P.val

variable (h:ActualOldRHSCellGeometryReceipt432 H C0 χ rank)
def actualOldRHSOwnPhysicalCell432(e:Link):Cell:=Classical.choose (ExistsUnique.exists (h.mid e))
def actualOldRHSFacePhysicalCell432(x:Psite)(j i:Fin 4):Cell:=
  if he:j≠i then Classical.choose (ExistsUnique.exists (h.face x j i he))
  else ⟨Classical.choose h.nonempty,Classical.choose_spec h.nonempty⟩

def actualOldRHSPhysicalCellComplex432:ActualPhysicalRepairCellComplex432 (n:=n)(Cell:=Cell) where
  owns:=actualOldRHSOwnPhysicalCell432 H C0 χ rank h
  closure:=fun c=>actualOldRHSPhysicalClosure432 c.val
  ownedMem:=fun e=>h.ownsMem e _ (Classical.choose_spec (ExistsUnique.exists (h.mid e)))
  lowerClosure:=fun c e he=>h.lower c _ e he (Classical.choose_spec (ExistsUnique.exists (h.mid e)))
  faceCell:=actualOldRHSFacePhysicalCell432 H C0 χ rank h
  faceWhole:=by
    intro x j i hj
    unfold actualOldRHSFacePhysicalCell432
    rw [dif_pos hj]
    exact h.faceWhole x j i _ hj (Classical.choose_spec (ExistsUnique.exists (h.face x j i hj)))

/-- The actual cell orientation mark comes from its uniquely
lowest physical site color. The original fixed numbering and
proper separation guarantee uniqueness on the genuine cells. -/
variable (m:Site n→PhysicalSignedTagGroup)
variable (hSites:∀P:Cell,(actualOldRHSRectSites432 P.val).Nonempty)
def actualOldRHSLowestSiteColor432(P:Cell):ℕ:=
  (actualOldRHSRectSites432 P.val).inf' (hSites P) χ
def actualOldRHSLowestColorSite432(P:Cell):Site n:=
  Classical.choose (show ∃x∈actualOldRHSRectSites432 P.val,χ x=
    actualOldRHSLowestSiteColor432 H C0 χ rank hSites P from
      Finset.exists_mem_eq_inf' (hSites P) χ)
def actualOldRHSCellSymmetry432(P:Cell):PhysicalSignedTagGroup:=
  m (actualOldRHSLowestColorSite432 H C0 χ rank hSites P)

/-- Transport the ACTUAL whole reference ordered net. A
reference shape is the corresponding inverse signed action
on integer rectangle offsets translated back to lower
corner zero. The actual earlier reference net must be fixed
before U, and the charge involution is the prescribed
entrywise conjugate (proven same group/chord map). --/
def actualOldRHSReferenceCoordinate432(P:Rect)(g:PhysicalSignedTagGroup)(x:Psite):Index:=
  let A:=actualOldRHSSpatial432 g⁻¹
  let u:Index:=fun i=>((actualOldRHSRectCoordinates432 P (actualOldRHSPhysicalSite432 x) i):ℤ)
  fun i=>A u i-min 0 (A (fun j=>(P.width j:ℤ)) i)

def actualOldRHSReferenceWidth432(P:Rect)(g:PhysicalSignedTagGroup):Fin 4→ℕ:=
  fun i=>(actualOldRHSSpatial432 g⁻¹ (fun j=>(P.width j:ℤ)) i).natAbs

variable (referenceNet:(Fin 4→ℕ)→List (Index→SU2))
variable (charge:PhysicalSignedTagGroup→SU2→SU2)

/-- All candidates retain actual reference list order; no
arbitrary sorting in current orientation. Outside cell
values are identity and never queried by the physical fit. -/
def actualOldRHSCellNet432(P:Cell):List (Psite→SU2):=
  let g:=actualOldRHSCellSymmetry432 H C0 χ rank m hSites P
  (referenceNet (actualOldRHSReferenceWidth432 P.val g)).map fun f x=>
    if actualOldRHSRectInside432 P.val (actualOldRHSPhysicalSite432 x) then
      charge g (f (actualOldRHSReferenceCoordinate432 P.val g x))
    else 1

/-- Complete genuine right-hand numerical repair instruction
from the actual physical color and cell data, fixed reference
ordered net and prescribed charge map. Geometry receipts are
attached to this literally computed roster. -/
def actualOldRHSDecodedInstruction432:ActualOldRHSRepairInstruction432 (n:=n) where
  Cell:=Cell
  cells:=actualOldRHSPhysicalCellComplex432 H C0 χ rank h
  rank:=fun P=>actualOldRHSRectRank432 P.val
  net:=actualOldRHSCellNet432 H C0 χ rank m hSites referenceNet charge

end
end Step17Source.Occupied.Marked
