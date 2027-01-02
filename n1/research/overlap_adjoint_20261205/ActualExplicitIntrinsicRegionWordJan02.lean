import ActualOldCumulativeDressedDuhamelWords432
import ActualCorrectedIntrinsicRegionReplayJan02

/-! Original region ordinal is evaluative only. Decode it into
the full ordered physical Duhamel word with actual absolute
path labels and all CAR choices before using it as an intrinsic
local source identity. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {F Read S:Type}[Fintype F][DecidableEq F][LinearOrder F]
variable {A B:PathMatrix F F}
variable (PS PG:F→F→Type)
variable (smap:∀i j,A.Path i j→PS i j)(gmap:∀i j,B.Path i j→PG i j)

structure ActualIntrinsicBareQuadJan02 where
  term:Bool×F×F
  mid:F
  path:PS term.2.1 mid
structure ActualIntrinsicNumberQuadJan02 where
  create:F
  remove:F
  path:PG create remove
structure ActualIntrinsicAdExpJan02(Q:Type) where
  slots:List (SignedSlot F)
  steps:List (Q×Bool)
structure ActualIntrinsicDuhamelJan02(Q:Type) where
  delta:Q
  outL outR:SignedSlot F
  adL adR:ActualIntrinsicAdExpJan02 Q

def actualIntrinsicBareQuadJan02(p:ActualOldSameBareQuadPath432 A):
    ActualIntrinsicBareQuadJan02 PS:=⟨p.term,p.mid,smap _ _ p.path⟩
def actualIntrinsicNumberQuadJan02(p:ActualOldNumberQuadPath432 B):
    ActualIntrinsicNumberQuadJan02 PG:=⟨p.create,p.remove,gmap _ _ p.path⟩

def actualIntrinsicBareAdJan02(p:ActualOldSameBareAdExpPath432 A):
    ActualIntrinsicAdExpJan02 (F:=F) (ActualIntrinsicBareQuadJan02 PS):=
  ⟨List.ofFn p.slots,List.ofFn (fun i=>(actualIntrinsicBareQuadJan02 PS smap (p.steps i).quad,(p.steps i).rightBranch))⟩
def actualIntrinsicNumberAdJan02(p:ActualOldNumberAdExpPath432 B):
    ActualIntrinsicAdExpJan02 (F:=F) (ActualIntrinsicNumberQuadJan02 PG):=
  ⟨List.ofFn p.slots,List.ofFn (fun i=>(actualIntrinsicNumberQuadJan02 PG gmap (p.steps i).quad,(p.steps i).rightBranch))⟩

def actualIntrinsicBareDuhamelJan02(p:ActualOldSameBareDuhamelPath432 A):
    ActualIntrinsicDuhamelJan02 (F:=F) (ActualIntrinsicBareQuadJan02 PS):=
  ⟨actualIntrinsicBareQuadJan02 PS smap p.delta,p.outL,p.outR,
    actualIntrinsicBareAdJan02 PS smap p.adL,actualIntrinsicBareAdJan02 PS smap p.adR⟩
def actualIntrinsicNumberDuhamelJan02(p:ActualOldNumberDuhamelPath432 B):
    ActualIntrinsicDuhamelJan02 (F:=F) (ActualIntrinsicNumberQuadJan02 PG):=
  ⟨actualIntrinsicNumberQuadJan02 PG gmap p.delta,p.outL,p.outR,
    actualIntrinsicNumberAdJan02 PG gmap p.adL,actualIntrinsicNumberAdJan02 PG gmap p.adR⟩

/-- True raw physical owner set (fixed raw seed universe), not
the selected subtype, and full selected structural word. BOTH
the outer choice ordinal and rotation ordinal are decoded.
Degree is recoverable from exact ordered steps.length; slots
length=degree+1, including the degree-zero empty step case. -/
structure ActualIntrinsicRegionWordJan02 [DecidableEq S] where
  owner:Finset S
  bare:List (ActualIntrinsicDuhamelJan02 (F:=F) (ActualIntrinsicBareQuadJan02 PS))
  conjugation:List (SignedSlot F×ActualIntrinsicAdExpJan02 (F:=F) (ActualIntrinsicNumberQuadJan02 PG))
  numberTail:List (ActualIntrinsicDuhamelJan02 (F:=F) (ActualIntrinsicNumberQuadJan02 PG))

variable [DecidableEq S]
def actualIntrinsicDressedRegionWordJan02
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (smap:∀i j,R.newest.Path i j→PS i j)(gmap:∀i j,B.Path i j→PG i j)
    (owner:Finset S)(choice:ActualOldDressedRegionChoice432 R J B):
    ActualIntrinsicRegionWordJan02 (S:=S) PS PG:=
  ⟨owner,(R.terms.get choice.rotationIndex).map (actualIntrinsicBareDuhamelJan02 PS smap),
    List.ofFn (fun i=>((choice.conjugation i).1,
      actualIntrinsicNumberAdJan02 PG gmap (choice.conjugation i).2)),
    choice.numberTail.map (actualIntrinsicNumberDuhamelJan02 PG gmap)⟩

/-- A genuine fixed original Fin roster uses each path once;
a structural word label contains all operands before any
numerical zero or canonical collision. No selected-subset
ordinal is stored as an intrinsic identity. -/
theorem actualIntrinsicDressedRegionWordBareLengthJan02
    (R:ActualOldSelectedDuhamelRegion432 F Read)(J:Matrix F F ℂ)
    (smap:∀i j,R.newest.Path i j→PS i j)(gmap:∀i j,B.Path i j→PG i j)
    (owner:Finset S)(choice:ActualOldDressedRegionChoice432 R J B):
    (actualIntrinsicDressedRegionWordJan02 PS PG R J smap gmap owner choice).bare.length=
      (R.terms.get choice.rotationIndex).length:=by simp [actualIntrinsicDressedRegionWordJan02]

end
end Step17Source.Occupied.Marked
