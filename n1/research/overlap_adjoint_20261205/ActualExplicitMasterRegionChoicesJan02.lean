import ActualExplicitRegionalFiniteReadsJan02

/-! Genuine finite Duhamel choice roster on the immutable
master compatible/repaired filled fields. Price proofs live
only on the actual selected physical chart (some z), never
on the arbitrary master numeric field (none). Structural
raw labels and ordered read lists are available before Used.
Source-only pending original native imports. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {N M:ℕ+}{Read Key I:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
local notation "k"=>j.val+1
local notation "FS0"=>fun (_:Unit)=>Fmaster
local notation "VS0"=>fun (_:Unit)=>Vmaster
local notation "SIGNM"=>actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
  Fmaster Vmaster regionOf k readF readVs query C.η C.K C.a
local notation "GRAPHM"=>explicitHybridGraph T prior FS0 VS0 regionOf readF readVs query () k

/-- Actual selected finite source structure, independent of the
current Used type, including complete old numbered choice
positions. No price or coefficient-based selection. -/
structure ActualExplicitMasterRegionSelectionsJan02 where
  sKeep:∀i l,Finset (SIGNM.Path i l)
  gKeep:∀i l,Finset (GRAPHM.Path i l)
  terms:List (List (ActualOldSameBareDuhamelPath432
    (fixedNewestSign T FS0 VS0 () regionOf readF readVs query j sKeep ()).bank))
  guard:List Read
  choices:List (ActualOldDressedRegionChoice432
    (fixedSignRegion T FS0 VS0 () regionOf readF readVs query j sKeep terms guard ())
    (liftSpin spinJ)
    (fixedNewestGraph T prior FS0 VS0 () regionOf readF readVs query j gKeep ()).bank)

variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
def actualExplicitMasterRegionWordJan02 (i:Fin d.choices.length):
    ActualOldDuhamelReadWord432 FS Read:=
  fixedDressedWord T prior FS0 VS0 () regionOf readF readVs query j
    d.sKeep d.gKeep d.terms d.guard (d.choices.get i) ()

/-- No master coefficient is needed to build the pregraph
registry: retain literal whole read list and original raw
letter sequence, including complete negative/read-only terms. -/
def actualExplicitMasterRegionReadJan02 (i:Fin d.choices.length):List Read:=
  (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).reads
def actualExplicitMasterRegionRawJan02 (i:Fin d.choices.length):List (SignedSlot FS):=
  (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).term.2

/-- Native structural-only registry on Unit. Its price is the
literal norm of its own filled-master coefficient (trivial
inequality); never used as a physical bound or selected
numeric term. The original graph registry reads only raw
letters, complete reads and numbered list positions. -/
def actualExplicitMasterRegionStructuralWordsJan02:
    List (ActualOldPricedNumberedWord432 FS Read Unit):=
  List.ofFn (fun i:Fin d.choices.length=>
    ⟨fun _=>actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i,
      actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i,
      fun _=>rfl,
      ‖(actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).term.1‖,
      fun _=>le_rfl⟩)

variable {Chart:Type}(Fc Vsc:Chart→Paper.GaugeField N)
local notation "FX"=>fun t:Option Chart=>t.elim Fmaster Fc
local notation "VX"=>fun t:Option Chart=>t.elim Vmaster Vsc

/-- The actual numerical region uses the same immutable master
label, transported to the physical Some z. No physical Used
zero chart is allowed to choose a different region/path keep. -/
def actualExplicitMasterRegionPhysicalWordJan02 (i:Fin d.choices.length)(z:Chart):
    ActualOldDuhamelReadWord432 FS Read:=
  fixedDressedWord T prior FX VX none regionOf readF readVs query j
    d.sKeep d.gKeep d.terms d.guard (d.choices.get i) (some z)

variable (hF:∀e,readF e≠[])(hV:∀e,readVs e≠[])
theorem actualExplicitMasterRegionPhysicalReadJan02(i:Fin d.choices.length)(z:Chart):
    (actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d Fc Vsc i z).reads=
      actualExplicitMasterRegionReadJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i:=by
  exact actualFixedDressedWordReadsJan02 T prior FX VX none regionOf readF readVs query j
    hF hV d.sKeep d.gKeep d.terms d.guard (d.choices.get i) (some z)

theorem actualExplicitMasterRegionPhysicalRawJan02(i:Fin d.choices.length)(z:Chart):
    (actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster
      regionOf readF readVs query j d Fc Vsc i z).term.2=
      actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i:=by
  exact actualFixedDressedWordRawJan02 T prior FX VX none regionOf readF readVs query j
    d.sKeep d.gKeep d.terms d.guard (d.choices.get i) (some z)

/-- Prices are attached only after the actual physical branch
and support have been chosen. Every numeric word retains its
actual master ordinal; no term is selected by numeric nonzero. -/
variable (price:Fin d.choices.length→ℝ)
variable (rawEq:∀i z,(actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster
  regionOf readF readVs query j d Fc Vsc i z).term.2=
    actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i)
variable (priceBound:∀i z,‖(actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster
  regionOf readF readVs query j d Fc Vsc i z).term.1‖≤price i)
def actualExplicitMasterRegionPricedWordsJan02:List (ActualOldPricedNumberedWord432 FS Read Chart):=
  List.ofFn (fun i:Fin d.choices.length=>
    ⟨actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d Fc Vsc i,
      actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i,
      rawEq i,price i,priceBound i⟩)

theorem actualExplicitMasterRegionErasedWordEqJan02 (i:Fin d.choices.length)(z:Chart):
    (actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i,
      (actualExplicitMasterRegionPhysicalWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d Fc Vsc i z).reads)=
    (actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i,
      actualExplicitMasterRegionReadJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i):=
  congrArg (Prod.mk (actualExplicitMasterRegionRawJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i))
    (actualExplicitMasterRegionPhysicalReadJan02 T prior Fmaster Vmaster regionOf readF readVs query j d Fc Vsc hF hV i z)

end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
