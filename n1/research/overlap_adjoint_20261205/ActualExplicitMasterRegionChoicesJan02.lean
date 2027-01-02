import ActualExplicitIntrinsicRegionWordJan02
import ActualExplicitRegionalFiniteReadsJan02
import ActualCorrectedFiniteRegionWordsJan02
import ActualCorrectedRegionWordPriceJan02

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

/-- The actual finite path and degree cutoff, with original guard
reads. All numbered terms and choices are now generated from this
fixed structural cut; no arbitrary list of chosen numerical words. -/
structure ActualExplicitMasterRegionKeepJan02 where
  sKeep:∀i l,Finset (SIGNM.Path i l)
  gKeep:∀i l,Finset (GRAPHM.Path i l)
  guard:List Read
  adDegree:ℕ
  bareWordDegree:ℕ
  numberTailDegree:ℕ

variable (K:ActualExplicitMasterRegionKeepJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
local notation "S1M"=>fixedNewestSign T FS0 VS0 () regionOf readF readVs query j K.sKeep ()
local notation "S0M"=>fixedOlderSign T FS0 VS0 () regionOf readF readVs query j K.sKeep ()
local notation "G1M"=>fixedNewestGraph T prior FS0 VS0 () regionOf readF readVs query j K.gKeep ()
local notation "G0M"=>fixedOlderGraph T prior FS0 VS0 () regionOf readF readVs query j K.gKeep ()

/-- Literal actual paired newest/older same base paths. The
physical stored-field query token is supplied at the common
hybrid-field query decoder, before either path is evaluated. -/
def actualExplicitMasterRegionSelectionsFromKeepJan02(hit:Read→Bool):
    ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j:=by
  let bareHit:=fun p:ActualOldSameBareQuadPath432 S1M.bank=>
    (actualOldSameBareQuadReads432 S1M.reads p++
      actualOldSameBareQuadReads432 S0M.reads
        (actualOldSameBareQuadRelabel432 S1M.bank S0M.bank (fun _ _=>Equiv.refl _) p)).any hit
  let numberHit:=fun p:ActualOldNumberQuadPath432 G1M.bank=>
    (actualOldNumberQuadReads432 G1M.reads p++
      actualOldNumberQuadReads432 G0M.reads
        (actualOldNumberQuadPull432 (fun _ _=>Equiv.refl _) p)).any hit
  let ts:=actualBareRegionTermsThroughJan02 S1M.bank bareHit K.adDegree K.bareWordDegree
  let R:=fixedSignRegion T FS0 VS0 () regionOf readF readVs query j K.sKeep ts K.guard ()
  exact ⟨K.sKeep,K.gKeep,ts,K.guard,
    actualDressedRegionChoicesThroughJan02 G1M.bank numberHit R (liftSpin spinJ)
      K.adDegree K.numberTailDegree⟩

variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
-- Actual primitive coefficient envelopes on the SAME newest /
-- older path types. Values bound physical Some z, never master
-- numerical fill. The derived word price is not a free callback.
local notation "SD1"=>fixedNewestSign T FS0 VS0 () regionOf readF readVs query j d.sKeep ()
local notation "SD0"=>fixedOlderSign T FS0 VS0 () regionOf readF readVs query j d.sKeep ()
local notation "GD1"=>fixedNewestGraph T prior FS0 VS0 () regionOf readF readVs query j d.gKeep ()
local notation "GD0"=>fixedOlderGraph T prior FS0 VS0 () regionOf readF readVs query j d.gKeep ()
local notation "RD"=>fixedSignRegion T FS0 VS0 () regionOf readF readVs query j d.sKeep d.terms d.guard ()

/-- Original selected ordinal is decoded immediately to its actual
full structural rotation/ad/tail record. The maps forget only
finite keep membership and relabel the very same original path
to a fixed full geometric reference grammar. -/
def actualExplicitMasterRegionIntrinsicChoiceJan02 {S:Type}[DecidableEq S]
    (PS PG:FS→FS→Type)
    (smap:∀i l,SD1.bank.Path i l→PS i l)
    (gmap:∀i l,GD1.bank.Path i l→PG i l)
    (owner:Finset S)(i:Fin d.choices.length):
    ActualIntrinsicRegionWordJan02 (S:=S) PS PG:=
  actualIntrinsicDressedRegionWordJan02 PS PG RD (liftSpin spinJ) smap gmap owner (d.choices.get i)

-- SAME full stage geometric label banks across every outer
-- region list, rank and finite keep. Identity fields and empty
-- read metadata in these references are shape-only, never
-- substituted in the actual numerical comparison.
def actualIntrinsicRegionSignReferenceJan02:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistorySymLiteralCumulativeSignPart432 C.spinHs (fun _=>1)
    (actualCenteredFineCut N C.spinStep.L C.cutF) C.η C.K (fun _=>[]) 1 C.a
def actualIntrinsicRegionGraphReferenceJan02:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualColorStationaryC
    (explicitIncomingBank prior C.spinStep (fun _=>1)
      (actualCenteredFineCut N C.spinStep.L C.cutF) (fun _=>[]) C.a)
    (actualOldHistorySymmetricProjectionBank432 C.spinHs (fun _=>1)
      (actualCenteredFineCut N C.spinStep.L C.cutF) C.η C.K (fun _=>[]) 1 C.a)
local notation "sRef"=>actualIntrinsicRegionSignReferenceJan02 T
local notation "gRef"=>actualIntrinsicRegionGraphReferenceJan02 T prior
local notation "slotRef"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
local notation "fRef"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "Ureg"=>actualHybridMidField432 Fmaster Vmaster regionOf k
local notation "Rreg"=>actualOldHybridSignReadMap432 readF readVs query regionOf k
def actualIntrinsicRegionSignReferenceIsoJan02:ActualOldColorPathLiftIso432 SIGNM sRef:=
  actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs Ureg (fun _=>1)
    fRef C.η C.K C.a Rreg (fun _=>[]) 1
def actualIntrinsicRegionGraphReferenceIsoJan02:ActualOldColorPathLiftIso432 GRAPHM gRef:=
  (explicitIncomingLiftIso prior C.spinStep Ureg (fun _=>1) fRef Rreg (fun _=>[]) C.a).stationaryC
    (actualOldHistorySymmetricProjectionIso432 C.spinHs Ureg (fun _=>1)
      fRef C.η C.K C.a Rreg (fun _=>[]) 1)

abbrev ActualIntrinsicRegionSignPathJan02 (i l:FS):Type:=
  sRef.Path (slotRef i).1 (slotRef l).1
abbrev ActualIntrinsicRegionGraphPathJan02 (i l:FS):Type:=
  gRef.Path (slotRef i).1 (slotRef l).1

/-- Actual chosen structural path is its original full countable
label, transported once by the true fixed stage shape iso.
Only finite keep membership proof is erased; no path equality
between independently selected finite subsets is assumed. -/
def actualIntrinsicRegionSignPathEmbedJan02(i l:FS)(p:SD1.bank.Path i l):
    ActualIntrinsicRegionSignPathJan02 T i l:=
  (actualIntrinsicRegionSignReferenceIsoJan02 T Fmaster Vmaster regionOf readF readVs query j).shape _ _ p.val
def actualIntrinsicRegionGraphPathEmbedJan02(i l:FS)(p:GD1.bank.Path i l):
    ActualIntrinsicRegionGraphPathJan02 T prior i l:=
  (actualIntrinsicRegionGraphReferenceIsoJan02 T prior Fmaster Vmaster regionOf readF readVs query j).shape _ _ p.val

theorem actualIntrinsicRegionSignPathEmbedInjJan02(i l:FS):
    Function.Injective (actualIntrinsicRegionSignPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i l):=by
  intro p p' h
  apply Subtype.ext
  exact ((actualIntrinsicRegionSignReferenceIsoJan02 T Fmaster Vmaster regionOf readF readVs query j).shape _ _).injective h
theorem actualIntrinsicRegionGraphPathEmbedInjJan02(i l:FS):
    Function.Injective (actualIntrinsicRegionGraphPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i l):=by
  intro p p' h
  apply Subtype.ext
  exact ((actualIntrinsicRegionGraphReferenceIsoJan02 T prior Fmaster Vmaster regionOf readF readVs query j).shape _ _).injective h

def actualExplicitMasterRegionAbsoluteChoiceJan02 {S:Type}[DecidableEq S]
    (owner:Finset S)(i:Fin d.choices.length):
    ActualIntrinsicRegionWordJan02 (S:=S)
      (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior):=
  actualExplicitMasterRegionIntrinsicChoiceJan02 T prior Fmaster Vmaster regionOf readF readVs query j d
    (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)
    (actualIntrinsicRegionSignPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j d)
    (actualIntrinsicRegionGraphPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j d)
    owner i

structure ActualExplicitMasterRegionPrimitivePricesJan02 where
  signNew:ActualOriginalPathPriceJan02 RD.newest
  signOld:ActualOriginalPathPriceJan02 RD.older
  graphNew:ActualOriginalPathPriceJan02 GD1.bank
  graphOld:ActualOriginalPathPriceJan02 GD0.bank

def actualExplicitMasterRegionPriceFromPrimitivesJan02
    (p:ActualExplicitMasterRegionPrimitivePricesJan02 T prior Fmaster Vmaster regionOf readF readVs query j d)
    (i:Fin d.choices.length):ℝ:=
  actualDressedRegionWordPriceJan02 GD1.bank (liftSpin spinJ) GD0.bank
    (fun _ _=>Equiv.refl _) p.graphNew p.graphOld RD p.signNew p.signOld (d.choices.get i)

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
