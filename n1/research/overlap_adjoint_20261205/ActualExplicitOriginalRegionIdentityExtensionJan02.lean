import ActualExplicitMasterRegionChoicesJan02
import ActualIntrinsicOriginalIdentityRegionJan02
import ActualExplicitOriginalRegionOrdinalJan02

/-! Exact original finite region identity extension. Compiles
only real FromKeep choices; outside identity retains its true
owner guard. No invented new term or numerical zero filter.
-/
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


variable (K:ActualExplicitMasterRegionKeepJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
variable (hit:Read→Bool)
local notation "d"=>actualExplicitMasterRegionSelectionsFromKeepJan02
  T prior Fmaster Vmaster regionOf readF readVs query j K hit
local notation "S1"=>fixedNewestSign T FS0 VS0 () regionOf readF readVs query j K.sKeep ()
local notation "S0"=>fixedOlderSign T FS0 VS0 () regionOf readF readVs query j K.sKeep ()
local notation "G1"=>fixedNewestGraph T prior FS0 VS0 () regionOf readF readVs query j K.gKeep ()
local notation "G0"=>fixedOlderGraph T prior FS0 VS0 () regionOf readF readVs query j K.gKeep ()
local notation "R"=>fixedSignRegion T FS0 VS0 () regionOf readF readVs query j d.sKeep d.terms d.guard ()

/-- The literal generated region bank has an actual
original ordinal giving exactly raw empty identity and the
complete original guard. It persists for arbitrary hit
predicate, including no nonempty admissible primitive. -/
theorem actualExplicitMasterRegionFromKeepIdentityExistsJan02:
    ∃i:Fin d.choices.length,
      (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).term=(1,[])∧
      (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).reads=d.guard:=by
  classical
  let bareHit:=fun p:ActualOldSameBareQuadPath432 S1.bank=>
    (actualOldSameBareQuadReads432 S1.reads p++
      actualOldSameBareQuadReads432 S0.reads
        (actualOldSameBareQuadRelabel432 S1.bank S0.bank (fun _ _=>Equiv.refl _) p)).any hit
  let numberHit:=fun p:ActualOldNumberQuadPath432 G1.bank=>
    (actualOldNumberQuadReads432 G1.reads p++
      actualOldNumberQuadReads432 G0.reads
        (actualOldNumberQuadPull432 (fun _ _=>Equiv.refl _) p)).any hit
  have hEmpty:[]∈d.terms:=actualIntrinsicEmptyBareRegionPresentJan02 S1.bank bareHit
    K.adDegree K.bareWordDegree
  have hREmpty:[]∈R.terms:=by
    unfold fixedSignRegion
    exact List.mem_map.mpr ⟨[],hEmpty,rfl⟩
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hREmpty
  obtain ⟨p,hp,hrot,htail⟩:=actualIntrinsicIdentityRegionChoicePresentJan02 G1.bank R
    (liftSpin spinJ) numberHit K.adDegree K.numberTailDegree i hi
  have hp0:p∈d.choices:=hp
  obtain ⟨n,hn⟩:=List.mem_iff_get.mp hp0
  refine ⟨n,?_⟩
  unfold actualExplicitMasterRegionWordJan02 fixedDressedWord
  rw [hn]
  apply actualIntrinsicIdentityRegionWordJan02
  · simp [fixedDressedChoice,hrot,hi]
  · simp [fixedDressedChoice,htail]

noncomputable def actualExplicitMasterRegionIdentityIndexJan02:Fin d.choices.length:=
  Classical.choose (actualExplicitMasterRegionFromKeepIdentityExistsJan02 T prior Fmaster Vmaster
    regionOf readF readVs query j K hit)

theorem actualExplicitMasterRegionIdentitySpecJan02:
    let i:=actualExplicitMasterRegionIdentityIndexJan02 T prior Fmaster Vmaster regionOf readF readVs query j K hit
    (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).term=(1,[])∧
    (actualExplicitMasterRegionWordJan02 T prior Fmaster Vmaster regionOf readF readVs query j d i).reads=d.guard:=
  Classical.choose_spec (actualExplicitMasterRegionFromKeepIdentityExistsJan02 T prior Fmaster Vmaster
    regionOf readF readVs query j K hit)

end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
end
