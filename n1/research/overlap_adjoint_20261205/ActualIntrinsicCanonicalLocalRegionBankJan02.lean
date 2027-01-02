import ActualIntrinsicPhysicalRegionDecodeJan02
import ActualCorrectedDeclaredPadNonemptyJan02
import ActualIntrinsicOwnerChartJan02
import ActualCorrectedRegionPrioritySourceJan02
import ActualCorrectedRegionGuardPacketJan02
import ActualCorrectedIntrinsicRegionFiniteKeepJan02

/-! Actual canonical local comparison region bank. Its full
selected seed mask retains every true Bad(V), the declared
pad is the original actual corrected pad, and the actual
sampled physical priority/tie is restricted to that type.
A requested intrinsic word must decode to exactly one
actual owner/rank and cover every actual region of the
requested local owner set, including its true identity
word if the original finite source offers that word.
No global coefficient witness or independent region rank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualOutputBadMagnitudeCoverage851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{I J:Type}[Fintype I][Nonempty I][DecidableEq I]
 [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder RawSeed][LinearOrder FS]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "T"=>S.template
local notation "C"=>T.common
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (regionCutF:Paper.Lattice N)(bRegion:ℕ)
local notation "r"=> (bRegion:ℝ)
local notation "X"=>actualExplicitCopiedInputQJan02 T V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "Seed"=>↥(actualChosenSeeds q.fineYes q.noiseYes Bad)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes Bad
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _

def actualIntrinsicCanonicalDeclaredStencilJan02(s:Seed):Finset (ActualMidStoredLink432 N):=
  actualCorrectedSelectedPadJan02 X C.gaugeStep.L regionCutF bRegion id q.fineYes q.noiseYes Bad s
local notation "stencil"=>actualIntrinsicCanonicalDeclaredStencilJan02 S V v cut Qcopy q regionCutF bRegion
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites bRegion
  (Finset.univ:Finset Seed) stencil
variable (comparisonPriority:RawSeed→ℝ)
local notation "pri"=>fun s:Seed=>comparisonPriority s.val

def actualIntrinsicCanonicalRegionOrderJan02:Regions≃Fin Regions.card:=
  actualCorrectedPhysicalPriorityOrderJan02 sites bRegion (Finset.univ:Finset Seed) stencil pri
local notation "order"=>actualIntrinsicCanonicalRegionOrderJan02 S V v cut Qcopy q regionCutF bRegion comparisonPriority

def actualIntrinsicCanonicalRegionOfJan02:
    ActualMidStoredLink432 N→Option (Fin Regions.card):=
  actualCorrectedOwnerRegionOfJan02 sites bRegion (Finset.univ:Finset Seed) stencil order

def actualIntrinsicCanonicalRegionOwnerRawJan02(j:Fin Regions.card):Finset RawSeed:=
  actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r (order.symm j).val
local notation "rawOwner"=>actualIntrinsicCanonicalRegionOwnerRawJan02 S V v cut Qcopy q regionCutF bRegion comparisonPriority
/-- Every actual selected canonical H500 owner is in the
genuine nonempty MID declared-region roster; no independent
region naming or positive coefficient is used. -/
theorem actualIntrinsicCanonicalEveryOwnerRegionJan02
    (hL:3≤C.gaugeStep.L)(o:Owner)
    (ho:o∈Finset.univ.image (originalFullSeedOwner851 sites r)):
    ∃j:Fin Regions.card,rawOwner j=actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o:=by
  classical
  obtain ⟨s,_,hs⟩:=Finset.mem_image.mp ho
  obtain ⟨e,he⟩:=actualCorrectedSelectedPadNonemptyJan02 C.gaugeStep.L hL C.hNM regionCutF
    X bRegion id q.fineYes q.noiseYes Bad s
  let Declared:=actualOriginalMIDDeclaredStencilUnion432 (Finset.univ:Finset Seed) stencil
  let d:Declared:=⟨e,Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,he⟩⟩
  let reg:Regions:=⟨actualCorrectedDeclaredOwnerJan02 sites bRegion (Finset.univ:Finset Seed) stencil d,
    Finset.mem_image.mpr ⟨d,Finset.mem_univ _,rfl⟩⟩
  have hOwn:reg.val=o:=by
    have hChosen:=actualCorrectedDeclaredOwnerSameJan02 C.gaugeStep.L regionCutF sites bRegion
      (Finset.univ:Finset Seed) stencil
      (fun s _ e he=>actualCorrectedSelectedPadOwnerMarginJan02 X C.gaugeStep.L regionCutF bRegion id
        q.fineYes q.noiseYes Bad s e he)
      d s (Finset.mem_univ _) he (actualMIDOwnerAdjacencyProjectionNonemptyJan02 C.gaugeStep.L regionCutF e)
    exact hChosen.trans hs
  refine ⟨order reg,?_⟩
  unfold actualIntrinsicCanonicalRegionOwnerRawJan02
  rw [Equiv.symm_apply_apply,hOwn]

variable (ownerKeys:Finset (Finset RawSeed))

/-- The exact local subset of actual nonempty regions, not
all possible owner labels and not all globally selected
coefficient branches. -/
def actualIntrinsicCanonicalLocalRegionRanksJan02:Finset (Fin Regions.card):=
  Finset.univ.filter (fun j=>rawOwner j∈ownerKeys)

variable (prior:ExplicitGraphState N)
local notation "Label"=>ActualIntrinsicRegionWordJan02 (S:=RawSeed)
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)

/-- Requested immutable raw owner label must select exactly
one actual local region rank. No default rank on q=0. -/
def actualIntrinsicCanonicalRegionRankDecodeJan02(l:Label):Option (Fin Regions.card):=by
  classical
  let js:=(actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy q
    regionCutF bRegion comparisonPriority ownerKeys).filter (fun j=>rawOwner j=l.owner)
  exact if h:js.card=1 then
    some (Classical.choose (Finset.card_pos.mp (by omega:js.card>0))) else none

/-- Complete requested word list must cover precisely the
actual local region ranks, exactly once. Original chronological
order is recovered from the actual sample priority; the
original common-chart reader later reverses it once. -/
def actualIntrinsicCanonicalRegionLabelsJan02(ls:List Label):
    Option (List (Fin Regions.card×Label)):=by
  classical
  exact do
    let rs←ls.mapM (fun l=>do
      let j←actualIntrinsicCanonicalRegionRankDecodeJan02 S V v cut Qcopy q
        regionCutF bRegion comparisonPriority ownerKeys prior l
      pure (j,l))
    let js:=rs.map Prod.fst
    if js.Nodup ∧ js.toFinset=actualIntrinsicCanonicalLocalRegionRanksJan02 S V v cut Qcopy q
      regionCutF bRegion comparisonPriority ownerKeys then
      some (rs.mergeSort fun a b=>a.1.val≤b.1.val)
    else none

end
end Step17Source.Occupied.Marked
