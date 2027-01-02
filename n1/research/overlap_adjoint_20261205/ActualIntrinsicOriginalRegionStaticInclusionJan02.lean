import ActualIntrinsicRegionWordPotentialInclusionJan02
import ActualIntrinsicPhysicalRegionDecodeJan02

/-! Source-level exact actual selected original FromKeep
region label is in the static finite reference potential
grammar, using original actual recursive path inclusion
and actual finite generated degree receipts. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Key I Seed:Type}{q:ℕ}
 [Fintype I][Nonempty I][DecidableEq I][DecidableEq Seed]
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
variable (R d ad bare tail:ℕ)(guard:List Read)(hit:Read→Bool)
local notation "K"=>actualIntrinsicMasterRegionKeepJan02 T prior Fmaster Vmaster regionOf
 readF readVs query j R d ad bare tail guard
local notation "D"=>actualExplicitMasterRegionSelectionsFromKeepJan02 T prior Fmaster Vmaster
 regionOf readF readVs query j K hit
local notation "F0"=>fun (_:Unit)=>Fmaster
local notation "V0"=>fun (_:Unit)=>Vmaster
local notation "S1"=>fixedNewestSign T F0 V0 () regionOf readF readVs query j D.sKeep ()
local notation "S0"=>fixedOlderSign T F0 V0 () regionOf readF readVs query j D.sKeep ()
local notation "G1"=>fixedNewestGraph T prior F0 V0 () regionOf readF readVs query j D.gKeep ()
local notation "G0"=>fixedOlderGraph T prior F0 V0 () regionOf readF readVs query j D.gKeep ()
local notation "RD"=>fixedSignRegion T F0 V0 () regionOf readF readVs query j D.sKeep D.terms D.guard ()
local notation "slotRef"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
local notation "PS"=>ActualIntrinsicRegionSignPathJan02 T
local notation "PG"=>ActualIntrinsicRegionGraphPathJan02 T prior
local notation "sKeep"=>fun i j=>actualIntrinsicReferenceSignKeepJan02 T R d (slotRef i).1 (slotRef j).1
local notation "gKeep"=>fun i j=>actualIntrinsicReferenceGraphKeepJan02 T prior R d (slotRef i).1 (slotRef j).1
local notation "smap"=>actualIntrinsicRegionSignPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j D
local notation "gmap"=>actualIntrinsicRegionGraphPathEmbedJan02 T prior Fmaster Vmaster regionOf readF readVs query j D

theorem actualIntrinsicOriginalSignPathKeepJan02(i l:FS)(p:S1.bank.Path i l):
    smap i l p∈sKeep i l:=by
  exact actualIntrinsicLocalSignKeepInReferenceJan02 T prior R d Fmaster Vmaster
    regionOf readF readVs query j ad bare tail guard (slotRef i).1 (slotRef l).1 p.val p.property

theorem actualIntrinsicOriginalGraphPathKeepJan02(i l:FS)(p:G1.bank.Path i l):
    gmap i l p∈gKeep i l:=by
  exact actualIntrinsicLocalGraphKeepInReferenceJan02 T prior R d Fmaster Vmaster
    regionOf readF readVs query j ad bare tail guard (slotRef i).1 (slotRef l).1 p.val p.property

local notation "bareHit"=>fun p:ActualOldSameBareQuadPath432 S1.bank=>
  (actualOldSameBareQuadReads432 S1.reads p++
    actualOldSameBareQuadReads432 S0.reads
      (actualOldSameBareQuadRelabel432 S1.bank S0.bank (fun _ _=>Equiv.refl _) p)).any hit
local notation "numberHit"=>fun p:ActualOldNumberQuadPath432 G1.bank=>
  (actualOldNumberQuadReads432 G1.reads p++
    actualOldNumberQuadReads432 G0.reads
      (actualOldNumberQuadPull432 (fun _ _=>Equiv.refl _) p)).any hit

/-- Actual selected original finite word has true chosen
stage degree caps (actual newest/older region transport
does not change ad degrees or raw word length). -/
theorem actualIntrinsicOriginalRegionDegreesJan02(i:Fin D.choices.length):
    let p:=D.choices.get i
    ((RD.terms.get p.rotationIndex).length≤bare∧
      ∀x∈RD.terms.get p.rotationIndex,x.adL.degree≤ad∧x.adR.degree≤ad) ∧
    (∀j,(p.conjugation j).2.degree≤ad)∧
    (p.numberTail.length≤tail∧∀x∈p.numberTail,x.adL.degree≤ad∧x.adR.degree≤ad):=by
  dsimp only
  let p:=D.choices.get i
  have hp:p∈D.choices:=List.get_mem _ _
  have hgen:p∈actualDressedRegionChoicesThroughJan02 G1.bank numberHit RD (liftSpin spinJ) ad tail:=by
    simpa [actualExplicitMasterRegionSelectionsFromKeepJan02] using hp
  have ht:=actualIntrinsicDressedRegionDegreeJan02 G1.bank numberHit RD (liftSpin spinJ) ad tail p hgen
  refine ⟨?_,ht.1,ht.2⟩
  have hb:(RD.terms.get p.rotationIndex)∈RD.terms:=List.get_mem _ _
  unfold fixedSignRegion at hb
  obtain ⟨w,hw,hEq⟩:=List.mem_map.mp hb
  have hw':w∈actualBareRegionTermsThroughJan02 S1.bank bareHit ad bare:=by
    simpa [actualExplicitMasterRegionSelectionsFromKeepJan02] using hw
  have hb':=actualIntrinsicBareRegionDegreeJan02 S1.bank bareHit ad bare w hw'
  rw [←hEq]
  refine ⟨by simpa using hb'.1,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hx
  simpa [pullBareDuhamel,pullBareAd] using hb'.2 z hz

theorem actualIntrinsicOriginalRegionStaticMemJan02(owner:Finset Seed)(i:Fin D.choices.length):
    actualExplicitMasterRegionAbsoluteChoiceJan02 T prior Fmaster Vmaster regionOf readF readVs query j D owner i∈
      actualIntrinsicReferencePotentialRegionWordsJan02 PS PG sKeep gKeep ad bare tail owner:=by
  unfold actualExplicitMasterRegionAbsoluteChoiceJan02 actualExplicitMasterRegionIntrinsicChoiceJan02
  have hd:=actualIntrinsicOriginalRegionDegreesJan02 T prior Fmaster Vmaster regionOf readF readVs query j
    R d ad bare tail guard hit i
  exact actualIntrinsicDressedRegionPotentialMemJan02 PS PG sKeep gKeep gmap
    (actualIntrinsicOriginalGraphPathKeepJan02 T prior Fmaster Vmaster regionOf readF readVs query j
      R d ad bare tail guard hit)
    ad bare tail RD (liftSpin spinJ) smap
    (actualIntrinsicOriginalSignPathKeepJan02 T prior Fmaster Vmaster regionOf readF readVs query j
      R d ad bare tail guard hit)
    owner (D.choices.get i) hd.1 hd.2.1 hd.2.2

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
