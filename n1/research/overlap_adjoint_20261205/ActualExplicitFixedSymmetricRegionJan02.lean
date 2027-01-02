import ActualExplicitStationaryPhysicalReadJan02
import ActualCorrectedSymmetricRegionJan02
import ActualOldResolvedWickCommonChart432

/-! Fixed finite kept original labels for all actual corrected hybrid
fields in one chart. Both newest and older numerics are resolved
on the one literal base newest keep; no keep or Duhamel order
reselected at a numerical chart value. Native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualFiniteSU2OverlapU01
open Matrix

section FixedCombinatorics
variable {F:Type}[Fintype F][DecidableEq F]
variable {A B:PathMatrix F F}(u:∀i j,A.Path i j≃B.Path i j)

def pullBareQuad (p:ActualOldSameBareQuadPath432 A):ActualOldSameBareQuadPath432 B:=
  actualOldSameBareQuadRelabel432 A B u p

def pullBareAdStep (p:ActualOldSameBareAdStep432 A):ActualOldSameBareAdStep432 B:=
  ⟨pullBareQuad u p.quad,p.rightBranch⟩

def pullBareAd (p:ActualOldSameBareAdExpPath432 A):ActualOldSameBareAdExpPath432 B:=
  ⟨p.degree,p.slots,fun i=>pullBareAdStep u (p.steps i)⟩

def pullBareDuhamel (p:ActualOldSameBareDuhamelPath432 A):ActualOldSameBareDuhamelPath432 B:=
  ⟨pullBareQuad u p.delta,p.outL,p.outR,pullBareAd u p.adL,pullBareAd u p.adR⟩

def pullNumberQuad (p:ActualOldNumberQuadPath432 A):ActualOldNumberQuadPath432 B:=
  actualOldNumberQuadPull432 u p

def pullNumberStep (p:ActualOldNumberAdStep432 A):ActualOldNumberAdStep432 B:=
  ⟨pullNumberQuad u p.quad,p.rightBranch⟩

def pullNumberAd (p:ActualOldNumberAdExpPath432 A):ActualOldNumberAdExpPath432 B:=
  ⟨p.degree,p.slots,fun i=>pullNumberStep u (p.steps i)⟩

def pullNumberDuhamel (p:ActualOldNumberDuhamelPath432 A):ActualOldNumberDuhamelPath432 B:=
  ⟨pullNumberQuad u p.delta,p.outL,p.outR,pullNumberAd u p.adL,pullNumberAd u p.adR⟩

theorem pullBareDuhamelRaw (terms:List (ActualOldSameBareDuhamelPath432 A)):
    (terms.map (pullBareDuhamel u)).flatMap (fun p=>[p.outL,p.outR])=
    terms.flatMap (fun p=>[p.outL,p.outR]) := by
  induction terms with
  | nil=>rfl
  | cons p ps ih=>simp [pullBareDuhamel,ih]

theorem pullNumberDuhamelRaw (terms:List (ActualOldNumberDuhamelPath432 A)):
    (terms.map (pullNumberDuhamel u)).flatMap (fun p=>[p.outL,p.outR])=
    terms.flatMap (fun p=>[p.outL,p.outR]) := by
  induction terms with
  | nil=>rfl
  | cons p ps ih=>simp [pullNumberDuhamel,ih]
end FixedCombinatorics

variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS" => XuGap.ActualFiniteSU2OverlapU01.Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C" => T.common
variable (Fσ Vstar:Chart→Paper.GaugeField N)(z0:Chart)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
local notation "U" z stage=>actualHybridMidField432 (Fσ z) (Vstar z) regionOf stage
local notation "r" stage=>actualOldHybridSignReadMap432 readF readVs query regionOf stage
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "SIGN" z stage =>
  actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
    (Fσ z) (Vstar z) regionOf stage readF readVs query C.η C.K C.a
/-- Actual same ordered hybrid graph, now from explicit preceding
physical stationary row. Keep original varying symmetric projection
and original Duhamel path construction. -/
def explicitHybridGraph (z:Chart)(stage:ℕ) :
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  actualColorStationaryC
    (explicitIncomingBank prior C.spinStep (U z stage) f (r stage) C.a)
    (actualOldHistorySymmetricProjectionBank432 C.spinHs (U z stage) f C.η C.K (r stage) 1 C.a)

local notation "GRAPH" z stage=>explicitHybridGraph T prior Fσ Vstar regionOf readF readVs query z stage

def explicitIncomingIso (A B:Paper.GaugeField N)
    (rA rB:(Paper.Lattice N×Fin 4)→List Read) :
    ActualOldColorPathLiftIso432
      (explicitIncomingBank prior C.spinStep A f rA C.a)
      (explicitIncomingBank prior C.spinStep B f rB C.a) := by
  cases prior <;> exact ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩

def explicitHybridGraphIso (z w:Chart)(stage older:ℕ) :
    ActualOldColorPathLiftIso432 (GRAPH z stage) (GRAPH w older) :=
  (explicitIncomingIso T prior (U z stage) (U w older) (r stage) (r older)).stationaryC
    (actualOldHistorySymmetricProjectionIso432 C.spinHs (U z stage) (U w older)
      f C.η C.K C.a (r stage) (r older) 1)

local notation "k"=>j.val+1
local notation "slot"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
variable (keepS:∀i l,Finset ((SIGN z0 k).Path i l))
variable (keepG:∀i l,Finset ((GRAPH z0 k).Path i l))

def signLiftAt (z:Chart)(stage:ℕ):
    ActualOldColorPathLiftIso432 (SIGN z0 stage) (SIGN z stage):=
  actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs (U z0 stage) (U z stage)
    f C.η C.K C.a (r stage) (r stage) 1

def graphLiftAt (z:Chart)(stage:ℕ):
    ActualOldColorPathLiftIso432 (GRAPH z0 stage) (GRAPH z stage):=
  explicitHybridGraphIso T prior Fσ Vstar regionOf readF readVs query z0 z stage stage

local notation "sLift" z=>signLiftAt T Fσ Vstar z0 regionOf readF readVs query z k
local notation "gLift" z=>graphLiftAt T prior Fσ Vstar z0 regionOf readF readVs query z k
local notation "sAnchor" z=>fun i l=>((sLift z0).shape i l).symm.trans ((sLift z).shape i l)
local notation "gAnchor" z=>fun i l=>((gLift z0).shape i l).symm.trans ((gLift z).shape i l)
local notation "sOld" z=>actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs
  (U z k) (U z j.val) f C.η C.K C.a (r k) (r j.val) 1
local notation "gOld" z=>explicitHybridGraphIso T prior Fσ Vstar regionOf readF readVs query z z k j.val

/-- One fixed newest base label type for all newest/older and all
actual chart values. The base-to-base inverse correction preserves
the precise indicated base keep even under a structural automorphism. -/
def fixedNewestSign (z:Chart):ActualOldResolvedPath432 FS FS Read:=
  actualOldResolvedColorChartPath432 (SIGN z0 k) (SIGN z k) (sAnchor z) keepS slot slot

def fixedOlderSign (z:Chart):ActualOldResolvedPath432 FS FS Read:=
  actualOldResolvedColorChartPath432 (SIGN z0 k) (SIGN z j.val)
    (fun i l=>(sAnchor z i l).trans ((sOld z).shape i l)) keepS slot slot

def fixedNewestGraph (z:Chart):ActualOldResolvedPath432 FS FS Read:=
  actualOldResolvedColorChartPath432 (GRAPH z0 k) (GRAPH z k) (gAnchor z) keepG slot slot

def fixedOlderGraph (z:Chart):ActualOldResolvedPath432 FS FS Read:=
  actualOldResolvedColorChartPath432 (GRAPH z0 k) (GRAPH z j.val)
    (fun i l=>(gAnchor z i l).trans ((gOld z).shape i l)) keepG slot slot

local notation "S1" z=>fixedNewestSign T Fσ Vstar z0 regionOf readF readVs query j keepS z
local notation "S0" z=>fixedOlderSign T Fσ Vstar z0 regionOf readF readVs query j keepS z
local notation "G1" z=>fixedNewestGraph T prior Fσ Vstar z0 regionOf readF readVs query j keepG z
local notation "G0" z=>fixedOlderGraph T prior Fσ Vstar z0 regionOf readF readVs query j keepG z

theorem fixedSignAnchorAtBase (i l:SpinSite N)(p:(SIGN z0 k).Path i l):
    (sAnchor z0 i l) p=p := Equiv.apply_symm_apply _ p

theorem fixedGraphAnchorAtBase (i l:SpinSite N)(p:(GRAPH z0 k).Path i l):
    (gAnchor z0 i l) p=p := Equiv.apply_symm_apply _ p

variable (terms:List (List (ActualOldSameBareDuhamelPath432 (S1 z0).bank)))
variable (guard:List Read)

/-- No new selected numerical term list: same exact original chosen
base Duhamel paths and ordered raw letters transported through
the common literal base path subtype. -/
def fixedSignRegion (z:Chart):ActualOldSelectedDuhamelRegion432 FS Read :=
  ⟨(S1 z).bank,(S0 z).bank,(S1 z).reads,(S0 z).reads,fun _ _=>Equiv.refl _,
    terms.map (List.map (pullBareDuhamel (fun _ _=>Equiv.refl _))),guard⟩

local notation "RR" z=>fixedSignRegion T Fσ Vstar z0 regionOf readF readVs query j keepS terms guard z

/-- Original choice at the exact same base chart. The map below
preserves every rotation term number, argument and ad degree. -/
variable (choice:ActualOldDressedRegionChoice432 (RR z0) (liftSpin spinJ) (G1 z0).bank)
def fixedDressedChoice (z:Chart):ActualOldDressedRegionChoice432 (RR z) (liftSpin spinJ) (G1 z).bank := by
  let i:Fin (RR z).terms.length :=
    ⟨choice.rotationIndex.val,by simpa [fixedSignRegion] using choice.rotationIndex.property⟩
  have hLetters:(actualOldRotationChosenReadWord432 (RR z) (liftSpin spinJ) i).term.2=
      (actualOldRotationChosenReadWord432 (RR z0) (liftSpin spinJ) choice.rotationIndex).term.2 := by
    dsimp [actualOldRotationChosenReadWord432,actualOldSameBareDuhamelTerm432,fixedSignRegion,i]
    simp only [List.get_map,pullBareDuhamelRaw]
  exact
    ⟨i,fun l=>
      let p:=choice.conjugation ⟨l.val,by simpa [hLetters] using l.property⟩
      (p.1,pullNumberAd (fun _ _=>Equiv.refl _) p.2),
     choice.numberTail.map (pullNumberDuhamel (fun _ _=>Equiv.refl _))⟩

local notation "CH" z=>fixedDressedChoice T prior Fσ Vstar z0 regionOf readF readVs query j
  keepS keepG terms guard choice z
local notation "shape" =>fun z i l=>(Equiv.refl ((G1 z).bank.Path i l))
local notation "word" z=>actualOldDressedRegionWord432 (shape z) (G1 z).reads (G0 z).reads
  (RR z) (liftSpin spinJ) (CH z)

def fixedDressedWord (z:Chart):ActualOldDuhamelReadWord432 FS Read:=word z

/-- Price is an actual complete selected physical price receipt.
Raw equality is purely structural for this fixed choice; retain
as explicit proof pending native replay. Neither can choose new
path or chart-dependent terms. -/
variable (price:ℝ)
variable (hRaw:∀z,(word z).term.2=(word z0).term.2)
variable (hPrice:∀z,‖(word z).term.1‖≤price)

def fixedPricedRegionWord :
    ActualOldPricedNumberedWord432 FS Read Chart :=
  actualOldPricedDressedRegionWord432 (fun z=>(G1 z).bank) (fun z=>(G0 z).bank)
    shape (fun z=>(G1 z).reads) (fun z=>(G0 z).reads) (fun z=>RR z)
      (liftSpin spinJ) (fun z=>CH z) (word z0).term.2 price hRaw hPrice

structure ActualExplicitFixedSymRegionChoiceJan02 where
  choice:ActualOldDressedRegionChoice432 (RR z0) (liftSpin spinJ) (G1 z0).bank
  price:ℝ
  rawEq:∀z,(fixedDressedWord T prior Fσ Vstar z0 regionOf readF readVs query j keepS keepG terms guard choice z).term.2=
      (fixedDressedWord T prior Fσ Vstar z0 regionOf readF readVs query j keepS keepG terms guard choice z0).term.2
  priceBound:∀z,‖(fixedDressedWord T prior Fσ Vstar z0 regionOf readF readVs query j keepS keepG terms guard choice z).term.1‖≤price

def fixedPricedFromChoice
    (d:ActualExplicitFixedSymRegionChoiceJan02 T prior Fσ Vstar z0 regionOf readF readVs query j keepS keepG terms guard):
    ActualOldPricedNumberedWord432 FS Read Chart:=
  fixedPricedRegionWord T prior Fσ Vstar z0 regionOf readF readVs query j keepS keepG terms guard
    d.choice d.price d.rawEq d.priceBound

/-- Actual complete selected finite source at the single original base
chart. This is deliberately finite input; full eventual completeness
requires all true price/summability limits. No numerical chart is
allowed to choose its own keep, rotation term/priority or ad order. -/
structure ActualExplicitFixedSymRegionSelectionsJan02 where
  sKeep:∀i l,Finset ((SIGN z0 k).Path i l)
  gKeep:∀i l,Finset ((GRAPH z0 k).Path i l)
  terms:List (List (ActualOldSameBareDuhamelPath432
    (fixedNewestSign T Fσ Vstar z0 regionOf readF readVs query j sKeep z0).bank))
  guard:List Read
  choices:List (ActualExplicitFixedSymRegionChoiceJan02 T prior Fσ Vstar z0 regionOf readF readVs query j sKeep gKeep terms guard)

def actualExplicitFixedSymmetricSelectedRegionWords
    (d:ActualExplicitFixedSymRegionSelectionsJan02 T prior Fσ Vstar z0 regionOf readF readVs query j):
    List (ActualOldPricedNumberedWord432 FS Read Chart):=
  d.choices.map (fixedPricedFromChoice T prior Fσ Vstar z0 regionOf readF readVs query j
    d.sKeep d.gKeep d.terms d.guard)

end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
end
