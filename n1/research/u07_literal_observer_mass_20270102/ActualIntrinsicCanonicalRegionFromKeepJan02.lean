import ActualIntrinsicCanonicalLocalRegionBankJan02
import ActualIntrinsicPhysicalRegionDecodeJan02
import ActualIntrinsicCorrectedAssignmentQueryJan02

/-! Produce the actual region words of a static local leaf
directly on its canonical physical seed completion. No
global coefficient branch or outside word choice is needed.
Use the true full priority ranks in the hybrid field, even
though only this leaf's local region words are kept in the
output list. The restricted list contains one selected
original choice per requested nonempty physical region. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder FS][LinearOrder (NativeSite M.val)]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "T"=>S.template
local notation "C"=>T.common
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (bits:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (b:ℕ)(priority:RawSeed→ℝ)(owners:Finset (Finset RawSeed))
variable (prior:ExplicitGraphState N)
variable (d0:ℝ)(χ:ℝ→ℝ)
variable (R d adDegree bareDegree tailDegree:ℕ)
local notation "fcut"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "X"=>actualExplicitCopiedInputQJan02 T V v cut Qcopy actualFirstIdentityChannel432
local notation "Seed"=>↥(actualChosenSeeds bits.fineYes bits.noiseYes (actualOutputBadSites X))
local notation "sites"=>generatedSeedSites X C.gaugeStep.L
  (id:NativeSite M.val→NativeSite M.val) bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "stencil"=>actualIntrinsicCanonicalDeclaredStencilJan02 S V v cut Qcopy bits fcut b
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites b
  (Finset.univ:Finset Seed) stencil
local notation "Rank"=>Fin Regions.card
local notation "regionOf"=>actualIntrinsicCanonicalRegionOfJan02 S V v cut Qcopy bits fcut b priority
local notation "rawOwner"=>actualIntrinsicCanonicalRegionOwnerRawJan02 S V v cut Qcopy bits fcut b priority
local notation "F0"=> (⟨C.forest.root,C.forest.route,C.forest.endpoint,C.forest.rootPath⟩:CommonForest N.val)
local notation "assigned"=>actualIntrinsicAssignedFromPadJan02 X C.gaugeStep.L fcut b
  bits.fineYes bits.noiseYes (actualOutputBadSites X)
local notation "raw"=>fun e:Link N.val=>[ActualOldPhysicalRead432.raw e]
local notation "repair"=>fun e:Link N.val=>[ActualOldPhysicalRead432.incoming e]
local notation "coarse"=>fun e:Link M.val=>[ActualOldPhysicalRead432.coarse e]
local notation "assignment"=>actualIntrinsicAssignmentSiteReadsJan02 X C.gaugeStep.L fcut b
local notation "rF"=>fineReadOfOriginal N C.gaugeStep.L C.cutF
  (correctedFineRead N M C.gaugeStep.L assigned F0 raw repair assignment coarse)
local notation "rVs"=>fineReadOfOriginal N C.gaugeStep.L C.cutF repair
local notation "query"=>actualCorrectedRegionStoredQueryJan02 fcut
  (actualRegionStoredPadQuerySiteReadsJan02 X C.gaugeStep.L fcut b)
local notation "Fm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L (fun _=>1) (fun _=>1) (fun _=>1) assigned F0 d0 χ)
local notation "Vm"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (fun _=>1)
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=RawSeed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)

/-- Fresh literal residual globalReads is empty; all actual
mandatory source reads are included separately by the
mandatory per-key packet. Thus this comparison guard adds
only its actual owner-boundary query registration. It is
retained even for the structural identity word. -/
def actualIntrinsicCanonicalRegionGuardJan02(j:Rank):List Read:=
  actualRegionOwnerGuardSiteReadsJan02 X C.gaugeStep.L (b:ℝ) (rawOwner j) []

/-- Same original fixed stage cut/degree roster as the
global master, applied to actual FULL physical regionOf. -/
def actualIntrinsicCanonicalRegionKeepJan02(j:Rank):=
  actualIntrinsicMasterRegionKeepJan02 T prior Fm Vm regionOf rF rVs query j
    R d adDegree bareDegree tailDegree
    (actualIntrinsicCanonicalRegionGuardJan02 S V v cut Qcopy bits b priority j)

def actualIntrinsicCanonicalRegionSelectionJan02(j:Rank):=
  actualExplicitMasterRegionSelectionsFromKeepJan02 T prior Fm Vm regionOf rF rVs query j
    (actualIntrinsicCanonicalRegionKeepJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree j)
    (actualCorrectedRegionPhysicalHitJan02 (N:=N)(M:=M) fcut regionOf j)

local notation "sel" j=>actualIntrinsicCanonicalRegionSelectionJan02 S V v cut Qcopy bits b priority prior d0 χ
  R d adDegree bareDegree tailDegree j
def actualIntrinsicCanonicalRegionEncodedChoicesJan02(j:Rank)(i:Fin (sel j).choices.length):Label:=
  actualExplicitMasterRegionAbsoluteChoiceJan02 T prior Fm Vm regionOf rF rVs query j
    (sel j) (rawOwner j) i

/-- Recover the real source ordinal of the requested word on
the actual local keep. Reject missing or duplicate source
records; no numerical-zero stand-in. -/
def actualIntrinsicCanonicalRegionChoiceIndexJan02(j:Rank)(l:Label):Option (Fin (sel j).choices.length):=
  actualIntrinsicRegionLocalChoiceJan02 (List.finRange (sel j).choices.length)
    (actualIntrinsicCanonicalRegionEncodedChoicesJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree j) l

abbrev ActualIntrinsicCanonicalRegionPickedJan02:Type:=
  Σ j:Rank,Fin (sel j).choices.length

/-- Chronological local list, selected against FULL ranks.
No regional rank is compressed before evaluating source
hybrid transitions. Every actual local region is present
once (including genuine identity, where requested). -/
def actualIntrinsicCanonicalRegionPickedJan02(ls:List Label):
    Option (List (ActualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree)):=do
  let rows←actualIntrinsicCanonicalRegionLabelsJan02 S V v cut Qcopy bits fcut b priority owners prior ls
  rows.mapM (fun jl=>do
    let i←actualIntrinsicCanonicalRegionChoiceIndexJan02 S V v cut Qcopy bits b priority prior d0 χ
      R d adDegree bareDegree tailDegree jl.1 jl.2
    pure ⟨jl.1,i⟩)

variable (p:ActualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority prior d0 χ
  R d adDegree bareDegree tailDegree)

/-- Literal original selected pregraph word, not a price.
A singleton selected local list uses the original physical
rank p.1 and exact ordinal p.2, not its index in the list. -/
def actualIntrinsicCanonicalRegionStructuralWordJan02:
    ActualOldDuhamelReadWord432 FS Read:=
  actualExplicitMasterRegionWordJan02 T prior Fm Vm regionOf rF rVs query p.1 (sel p.1) p.2

def actualIntrinsicCanonicalRegionSingletonJan02:
    List (ActualOldPricedNumberedWord432 FS Read Unit):=
  let w:=actualIntrinsicCanonicalRegionStructuralWordJan02 S V v cut Qcopy bits b priority prior d0 χ
    R d adDegree bareDegree tailDegree p
  [⟨fun _=>w,w.term.2,fun _=>rfl,‖w.term.1‖,fun _=>le_rfl⟩]

local notation "Owner"=>originalFullSeedComponent851 sites (b:ℝ)
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset"=>actualIntrinsicCanonicalOwnerRosterJan02 S V v cut Qcopy bits (b:ℝ) owners

/-- Reattach the exact actual physical owner of the original
rank to the requested local Bset. A possible raw-owner key
not actually selected cannot manufacture a native gas key.
No arbitrary outside regionNameIso is needed. -/
def actualIntrinsicCanonicalRegionLocalOwnerJan02:
    Option (↥Bset):=by
  classical
  let Q:=Bset.filter (fun o=>
    actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ) o=rawOwner p.1)
  exact if h:Q.card=1 then
    let o:=Classical.choose (Finset.card_pos.mp (by omega:Q.card>0))
    some ⟨o,(Finset.mem_filter.mp
      (Classical.choose_spec (Finset.card_pos.mp (by omega:Q.card>0)))).1⟩
    else none

/-- Type-level owner decoder is unique on the actual local
Bset by the literal intrinsic raw-owner injectivity. -/
theorem actualIntrinsicCanonicalRegionLocalOwnerUniqueJan02
    (o o':↥Bset)
    (ho:actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ) o.val=rawOwner p.1)
    (ho':actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy bits (b:ℝ) o'.val=rawOwner p.1):
    o=o':=by
  apply Subtype.ext
  exact actualIntrinsicCanonicalOwnerRawInjectiveJan02 S V v cut Qcopy bits (b:ℝ)
    owners o.val o'.val o.property (ho.trans ho'.symm)

/-- Original actual local comparison word carrier. Every
picked region contributes exactly one selected singleton
with its actual physical owner and original word. The
original common-chart reader reverses this chronological
array once. Owners whose true declared region is empty
have no comparison word, not an invented identity role. -/
def actualIntrinsicCanonicalOwnedRegionSingletonsJan02(ls:List Label):
    Option (List ((↥Bset)×List (ActualOldPricedNumberedWord432 FS Read Unit))):=do
  let picked←actualIntrinsicCanonicalRegionPickedJan02 S V v cut Qcopy bits b priority owners prior d0 χ
    R d adDegree bareDegree tailDegree ls
  picked.mapM (fun r=>do
    let o←actualIntrinsicCanonicalRegionLocalOwnerJan02 S V v cut Qcopy bits b priority owners prior
      d0 χ R d adDegree bareDegree tailDegree r
    pure (o,actualIntrinsicCanonicalRegionSingletonJan02 S V v cut Qcopy bits b priority prior
      d0 χ R d adDegree bareDegree tailDegree r))

/-- Header's actual owned-word comparison support receiver
uses one word per region, whereas the branch compiler's
actual original finite source is a singleton list. These
two views are produced by the same original selected word,
not by selecting an arbitrary head of a general list. -/
def actualIntrinsicCanonicalOwnedRegionWordsJan02(ls:List Label):
    Option (List ((↥Bset)×ActualOldPricedNumberedWord432 FS Read Unit)):=do
  let rows←actualIntrinsicCanonicalOwnedRegionSingletonsJan02 S V v cut Qcopy bits b priority owners prior
    d0 χ R d adDegree bareDegree tailDegree ls
  rows.mapM (fun x=>match x.2 with
    | [w]=>some (x.1,w)
    | _=>none)

variable {Chart:Type}(Fc Vsc:Chart→Paper.GaugeField N)

/-- Actual same selected original word at a physical chart
point, no change of local finite keep. The caller must
establish the chart's complete original physical read
agreement and actual rooted numerical price. -/
def actualIntrinsicCanonicalRegionPhysicalWordJan02(z:Chart):ActualOldDuhamelReadWord432 FS Read:=
  actualExplicitMasterRegionPhysicalWordJan02 T prior Fm Vm regionOf rF rVs query p.1 (sel p.1)
    Fc Vsc p.2 z

end
end Step17Source.Occupied.Marked
