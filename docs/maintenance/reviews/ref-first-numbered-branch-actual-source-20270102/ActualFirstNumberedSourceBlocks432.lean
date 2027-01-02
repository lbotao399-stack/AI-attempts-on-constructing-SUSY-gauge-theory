import ActualFirstDirectAssignmentSource432
import ActualFirstCenteredBranchRoster432
import Step05ActualCanonicalExteriorInputSourceWords432
import Step05ActualFirstRawMarkerOriginParity432
import ActualComparisonCanonicalCARCore432

/-! Numbered original raw site blocks, comparison whole-word local
CAR blocks, and inherited actual basis-origin blocks. Fixed scalar
origin records survive empty exterior words. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851

variable {V f:Type*}[DecidableEq V]
structure ActualNumberedBlockWord432(V f:Type*) where
  scalar:ℂ
  word:List f
  origins:Finset V

def numberedBlockChoices432 {σ:Type*}:List (List (ActualNumberedBlockWord432 V σ))→
    List (List (ActualNumberedBlockWord432 V σ))
  | []=>[[]]
  | b::rest=>b.flatMap fun w=>(numberedBlockChoices432 rest).map (List.cons w)

def numberedBlockWord432 {σ:Type*}(l:List (ActualNumberedBlockWord432 V σ)):
    List (σ×Finset V):=
  l.flatMap fun w=>w.word.map fun p=>(p,w.origins)

def numberedBlockScalar432 {σ:Type*}(l:List (ActualNumberedBlockWord432 V σ)):ℂ:=
  (l.map ActualNumberedBlockWord432.scalar).prod

def numberedInversions432:List ℕ→ℕ
  | []=>0
  | i::l=>(l.filter fun j=>j<i).length+numberedInversions432 l

variable {N:ℕ+}
def markedMIDSite432:RawPhysicalMark N→Paper.Lattice N
  | .strength x ..=>x
  | .bilinear x _=>x

abbrev RawNumberedOccurrence432 (V:Type*)(N:ℕ+):=V×RawPhysicalMark N

/-- Original numbered marker positions grouped by actual MID
fermion site, stable within each site. No numerical filter. -/
def actualNumberedRawSiteGroups432(l:List (RawNumberedOccurrence432 V N)):
    List (List ((RawNumberedOccurrence432 V N)×ℕ)):=by
  classical
  let sites:List (Paper.Lattice N):=(l.map (markedMIDSite432∘Prod.snd)).eraseDups
  exact sites.map fun x=>l.zipIdx.filter fun p=>markedMIDSite432 p.1.2=x

def actualNumberedRawGroupingSign432(l:List (RawNumberedOccurrence432 V N)):ℂ:=
  (-1:ℂ)^(numberedInversions432
    (((actualNumberedRawSiteGroups432 l).flatten.filter
      fun p=>actualFirstRawMarkOdd432 p.1.2).map Prod.snd))

/-- Only the twelve actual author slots of this original raw
MID site; every local basis subset retained including empty. -/
def rawMIDAuthorSlots432(x:Paper.Lattice N):Finset (Slot N):=by
  classical
  exact Finset.univ.image (fun p:Fin 4×Fin 3=>slotEquiv N (x,p.1,p.2))

def actualNumberedRawSiteWords432(U:Paper.GaugeField (N*2))
    (g:List ((RawNumberedOccurrence432 V N)×ℕ)):List (ActualNumberedBlockWord432 V (Slot N)):=
  match g with
  | []=>[]
  | a::rest=>
    let marks:List (RawPhysicalMark N):=(a::rest).map fun p=>p.1.2
    let origins:Finset V:=((a::rest).map fun p=>p.1.1).toFinset
    let x:=markedMIDSite432 a.1.2
    ((rawMIDAuthorSlots432 x).powerset.toList).map fun S=>
      ⟨jointGaugeWord N marks U*
        actualOutputCoefficient S (authorMap N (actualCenteredAuthor N (heldSpinWord N marks))),
        S.sort,origins⟩

/-- Whole original reverse reverses the site BLOCK ORDER after
the cross-site stable grouping, in addition to its existing
within-block reverse. Isolated bilinear −6/+6 cancels inside
actualCenteredAuthor, before the positive local basis price. -/
def actualNumberedRawWords432(U:Paper.GaugeField (N*2))(l:List (RawNumberedOccurrence432 V N)):
    List (List (ActualNumberedBlockWord432 V (Slot N))):=
  numberedBlockChoices432
    ((actualNumberedRawSiteGroups432 l).reverse.map (actualNumberedRawSiteWords432 U))

section Comparison
variable [DecidableEq f]
def underlyingSlot432:SignedSlot f→f
  | .inl i=>i
  | .inr i=>i

def removalBool432:SignedSlot f→Bool
  | .inl _=>false
  | .inr _=>true

abbrev ComparisonNumberedTerm432(V f:Type*):=V×PhysicalComparisonTerm f

/-- Each true original chosen region term retains its origin;
the full ordered concatenation is the actual whole CAR word
before symbol conversion. -/
def actualNumberedComparisonSlots432(l:List (ComparisonNumberedTerm432 V f)):
    List (V×SignedSlot f):=
  l.flatMap fun p=>p.2.2.map fun q=>(p.1,q)

def actualNumberedComparisonModeGroups432(l:List (ComparisonNumberedTerm432 V f)):
    List (List ((V×SignedSlot f)×ℕ)):=by
  classical
  let w:=actualNumberedComparisonSlots432 l
  let modes:List f:=(w.map (underlyingSlot432∘Prod.snd)).eraseDups
  exact modes.map fun x=>w.zipIdx.filter fun p=>underlyingSlot432 p.1.2=x

def actualNumberedComparisonGroupSign432(l:List (ComparisonNumberedTerm432 V f)):ℂ:=
  (-1:ℂ)^(numberedInversions432 ((actualNumberedComparisonModeGroups432 l).flatten.map Prod.snd))

/-- Exact whole CAR symbol local choices after the native
repeated-mode automaton, with +1/2 on either ordered two-slot
word. The chosen original coefficient remains at its source
region, not duplicated per surviving mode or contact. -/
def actualNumberedComparisonModeWords432(g:List ((V×SignedSlot f)×ℕ)):
    List (ActualNumberedBlockWord432 V (SignedSlot f)):=
  match g with
  | []=>[]
  | a::rest=>
    let x:=underlyingSlot432 a.1.2
    let origins:=((a::rest).map fun p=>p.1.1).toFinset
    let state:=(a::rest).foldl (fun s p=>actualLocalCARAppend s (removalBool432 p.1.2))
      ActualLocalCARState.unit
    match state with
    | .zero=>[]
    | .unit=>[⟨1,[],origins⟩]
    | .create=>[⟨1,[.inl x],origins⟩]
    | .remove=>[⟨1,[.inr x],origins⟩]
    | .createRemove=>[⟨1,[.inl x,.inr x],origins⟩,⟨1/2,[],origins⟩]
    | .removeCreate=>[⟨1,[.inr x,.inl x],origins⟩,⟨1/2,[],origins⟩]

def actualNumberedComparisonWords432(l:List (ComparisonNumberedTerm432 V f)):
    List (List (ActualNumberedBlockWord432 V (SignedSlot f))):=
  numberedBlockChoices432
    ((actualNumberedComparisonModeGroups432 l).map actualNumberedComparisonModeWords432)

/-- Original region scalar factors retained exactly once,
including scalar/empty-word region and every original chosen
resolved countable term. -/
def actualComparisonOriginalScalarBlocks432(l:List (ComparisonNumberedTerm432 V f)):
    List (ActualNumberedBlockWord432 V (SignedSlot f)):=
  l.map fun p=>⟨p.2.1,[],{p.1}⟩

end Comparison

end Step17Source.Occupied.Marked.OlderReferenceFirst
