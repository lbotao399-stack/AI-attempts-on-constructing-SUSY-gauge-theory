import Step05ActualOriginalRepairRectCuts432
import Step05ActualOriginalCanonicalColorRecord432

/-! Literal original descending rectangular cell producer at finite
period: periodic IDs, all actually meeting local lifts (3 choices per
coordinate, uniqueness at original side condition), endpoint cuts,
parent rank by actual original site-color set, retained facets.
No alternative grid. Mathematical proof of periodic canonical
coherence and CellComplex registration in original ξ note; native
proofs of these remaining obligations not asserted here. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section

/-- True rectangle vertices/sites, including fixed coordinates. -/
abbrev RectSites (P:Rect):Type:=∀j:Fin 4, ↥(Finset.Icc (P.lo j) (P.hi j))

def rectSiteIndex (P:Rect)(q:RectSites P):Index:=fun j=>(q j).val

variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def rectOriginalColorSet432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:Rect):Finset (Fin (Fintype.card (ActualNormalizedInstructionRecord432 r))):=
  Finset.univ.image (fun q:RectSites P=>actualOriginalInstructionColor432 r a (rectSiteIndex P q))

/-- Original injective numbering of a parent's SET of site colors. -/
def rectOriginalRank432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:Rect):ℕ:=
  (Fintype.equivFin _ (rectOriginalColorSet432 r a P)).val

theorem rectRankEqColorSet432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P Q:Rect)(h:rectOriginalRank432 r a P=rectOriginalRank432 r a Q):
    rectOriginalColorSet432 r a P=rectOriginalColorSet432 r a Q:=by
  apply (Fintype.equivFin _).injective
  exact Fin.ext h

/-- Literal geometric facets: freeze exactly one positive coordinate
at a lower or upper endpoint of the retained rectangle. -/
def freezeFacet432 (P:Rect)(j:Fin 4)(upper:Bool):Rect where
  lo:=fun i=>if i=j then (if upper then P.hi i else P.lo i) else P.lo i
  hi:=fun i=>if i=j then (if upper then P.hi i else P.lo i) else P.hi i
  ordered:=by intro i;by_cases he:i=j <;> simp [he,P.ordered]

def actualFacets432 (P:Rect):Finset Rect:=
  ((active P).product (Finset.univ:Finset Bool)).image
    (fun jb=>freezeFacet432 P jb.1 jb.2)

theorem freezeFacet_subrect432 (P:Rect)(j:Fin 4)(upper:Bool):
    subrect (freezeFacet432 P j upper) P:=by
  intro i
  by_cases he:i=j
  · cases upper <;> simp [freezeFacet432,he,P.ordered]
  · simp [freezeFacet432,he]

theorem freezeFacet_active432 (P:Rect)(j:Fin 4)(upper:Bool):
    active (freezeFacet432 P j upper)=(active P).erase j:=by
  classical
  ext i
  by_cases he:i=j <;> simp [active,freezeFacet432,he]

theorem freezeFacet_dim432 (P:Rect)(j:Fin 4)(upper:Bool)(hj:j∈active P):
    dim (freezeFacet432 P j upper)=dim P-1:=by
  simp [dim,freezeFacet_active432,Finset.card_erase_of_mem hj]

/-- Finite periodic rectangle identifier: exact lower corner mod n
and four integer side lengths <=4H, including zeros. No orientation
or arbitrary affine frame stored in a geometric cell ID. -/
abbrev PeriodicRect432 (n H:ℕ):=Site n×(Fin 4→Fin (4*H+1))

def standardRectLift432 {H:ℕ}(P:PeriodicRect432 n H):Rect where
  lo:=fun j=>((P.1 j).val:ℤ)
  hi:=fun j=>((P.1 j).val:ℤ)+(P.2 j).val
  ordered:=by intro j;omega

def shiftRect432 (P:Rect)(t:Index):Rect where
  lo:=fun j=>P.lo j+t j
  hi:=fun j=>P.hi j+t j
  ordered:=fun j=>add_le_add_right (P.ordered j) _

def normalizeRect432 (H:ℕ)(P:Rect)(h:∀j,P.hi j-P.lo j≤(4*H:ℤ)):
    PeriodicRect432 n H:=
  (fun j=>(P.lo j:ZMod n),fun j=>⟨(P.hi j-P.lo j).toNat,by
    have hh:=P.ordered j
    omega⟩)

theorem rectWidthSub432 {P R:Rect}(h:subrect R P)(j:Fin 4):
    R.hi j-R.lo j≤P.hi j-P.lo j:=by
  have h:=h j
  omega

/-- A meeting lift, and only one, can have period shifts in
{-n,0,n} in each coordinate on the original large side. This
constructor lists exactly those 3^4 candidates and tests meeting. -/
def periodicLocalLifts432 {H:ℕ}(P Q:PeriodicRect432 n H):Finset Rect:=
  ((Finset.univ:Finset (Fin 4→Fin 3)).image
    (fun a=>shiftRect432 (standardRectLift432 Q)
      (fun j=>(n:ℤ)*(((a j).val:ℤ)-1)))).filter
    (fun R=>meets (standardRectLift432 P) R)

def periodicParentLifts432 {H:ℕ}(parents:Finset (PeriodicRect432 n H))
    (P:PeriodicRect432 n H):Finset Rect:=
  parents.biUnion (periodicLocalLifts432 P)

/-- Actual retained lifted pieces in this parent's genuine local
meeting list; rank is the exact original site-color-set numbering.
Shift/coherence and periodic color equality are the explicit
remaining native proof inputs, not new numerical parameters. -/
def periodicRetainedLifts432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(P:PeriodicRect432 n H):Finset Rect:=
  let Ps:=periodicParentLifts432 parents P
  (cutPieces Ps (standardRectLift432 P)).filter
    (retainedPiece Ps (rectOriginalRank432 r a) (standardRectLift432 P))

def periodicRetainedPieces432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H))(P:PeriodicRect432 n H):
    Finset (PeriodicRect432 n H):=
  (periodicRetainedLifts432 r a parents P).attach.image
    (fun R=>normalizeRect432 H R.val (fun j=>by
      have hm:=Finset.mem_filter.mp R.property
      have hs:=cutPiece_subrect _ _ _ hm.1
      have hw:=rectWidthSub432 hs j
      change R.val.hi j-R.val.lo j≤
        ((P.1 j).val:ℤ)+(P.2 j).val-(P.1 j).val at hw
      have hb:((P.2 j).val:ℤ)≤(4*H:ℤ):=by exact_mod_cast Nat.le_of_lt_succ (P.2 j).isLt
      omega))

def periodicRetainAll432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (parents:Finset (PeriodicRect432 n H)):Finset (PeriodicRect432 n H):=
  parents.biUnion (periodicRetainedPieces432 r a parents)

def periodicFacets432 {H:ℕ}(P:PeriodicRect432 n H):Finset (PeriodicRect432 n H):=
  (actualFacets432 (standardRectLift432 P)).attach.image (fun R=>
    normalizeRect432 H R.val (fun j=>by
      obtain ⟨⟨i,b⟩,_,he⟩:=Finset.mem_image.mp R.property
      rw [←he]
      have hw:=rectWidthSub432 (freezeFacet_subrect432 (standardRectLift432 P) i b) j
      change (freezeFacet432 (standardRectLift432 P) i b).hi j-
        (freezeFacet432 (standardRectLift432 P) i b).lo j≤
        ((P.1 j).val:ℤ)+(P.2 j).val-(P.1 j).val at hw
      have hb:((P.2 j).val:ℤ)≤(4*H:ℤ):=by exact_mod_cast Nat.le_of_lt_succ (P.2 j).isLt
      omega))

/-- Exactly five descending actual retained passes, dimension 4 to 0,
starting with the original ξ cubes. No extra synthetic pieces. -/
def actualDescendingCells432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup):
    ℕ→Finset (PeriodicRect432 n H)→Finset (PeriodicRect432 n H)
  | 0,_=>∅
  | k+1,parents=>
      let retained:=periodicRetainAll432 r a parents
      retained∪actualDescendingCells432 r a k (retained.biUnion periodicFacets432)

-- Literal final cell list is actualDescendingCells432 r a 5 originalCubes.
end
end XuGap.ActualRepairRectCuts432