import ActualExplicitMasterRegionChoicesJan02
import ActualCorrectedFixedRegionNumericReplayJan02
import ActualOldSelectedDuhamelReadEq432

/-! Actual fixed selected regional word, full same-class numerical
replay. Four original sign/graph read agreements on the immutable
kept base label type are supplied by the actual physical fields
on their own complete read list. A native source candidate. -/
namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
  [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (Fm Vm:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)
variable (j:Fin q)
variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fm Vm regionOf readF readVs query j)
variable (Fc Vsc:Chart→Paper.GaugeField N)(z w:Chart){agree:Read→Prop}
variable (hF:∀e,(∀b∈readF e,agree b)→Fc z e=Fc w e)
variable (hV:∀e,(∀b∈readVs e,agree b)→Vsc z e=Vsc w e)
variable (hFn:∀e,readF e≠[])(hVn:∀e,readVs e≠[])
local notation "FX"=>fun t:Option Chart=>t.elim Fm Fc
local notation "VX"=>fun t:Option Chart=>t.elim Vm Vsc
local notation "S1" x=>fixedNewestSign T FX VX none regionOf readF readVs query j d.sKeep (some x)
local notation "S0" x=>fixedOlderSign T FX VX none regionOf readF readVs query j d.sKeep (some x)
local notation "G1" x=>fixedNewestGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some x)
local notation "G0" x=>fixedOlderGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some x)
local notation "RR" x=>fixedSignRegion T FX VX none regionOf readF readVs query j d.sKeep d.terms d.guard (some x)
local notation "CH" x i=>fixedDressedChoice T prior FX VX none regionOf readF readVs query j
    d.sKeep d.gKeep d.terms d.guard (d.choices.get i) (some x)
local notation "word" x i=>actualExplicitMasterRegionPhysicalWordJan02 T prior Fm Vm
    regionOf readF readVs query j d Fc Vsc i x

/-- The actual complete word carries all its bare delta, bare
left/right ad, original guard, conjugation and number-tail
read occurrences, including those of deleted CAR letters.
The shape alignment is literal refl on its fixed base keep.
No arbitrary coefficient callback enters. -/
theorem actualFixedRegionPhysicalWordReplayJan02(i:Fin d.choices.length)
    (hr:∀b∈(word z i).reads,agree b):
    word z i=word w i:=by
  let hs1:=actualFixedNewestSignNumericReadJan02 T FX VX none (some z) (some w)
    regionOf readF readVs query hF hV j d.sKeep hFn hVn
  let hs0:=actualFixedOlderSignNumericReadJan02 T FX VX none (some z) (some w)
    regionOf readF readVs query hF hV j d.sKeep hFn hVn
  let hg1:=actualFixedNewestGraphNumericReadJan02 T prior FX VX none (some z) (some w)
    regionOf readF readVs query hF hV j d.gKeep hFn hVn
  let hg0:=actualFixedOlderGraphNumericReadJan02 T prior FX VX none (some z) (some w)
    regionOf readF readVs query hF hV j d.gKeep hFn hVn
  let p:=CH z i
  let p':=CH w i
  let rot:=actualOldRotationChosenReadWord432 (RR z) (liftSpin spinJ) p.rotationIndex
  let rot':=actualOldRotationChosenReadWord432 (RR w) (liftSpin spinJ) p'.rotationIndex
  have hrot:rot.term=rot'.term:=by
    unfold rot rot' actualOldRotationChosenReadWord432
    apply actualOldSameDuhamelTermChartReadEq432 hs1 hs0 _ _ (fun _ _ _=>rfl)
    intro a ha b hb
    apply hr b
    unfold actualExplicitMasterRegionPhysicalWordJan02 fixedDressedWord
      actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432
      actualOldConjugatedRotationWord432 actualOldRotationChosenReadWord432
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨a,ha,hb⟩))))))
  have hc:=actualNumberConjugationChartCoeffJan02 hg1 rot rot' hrot p.conjugation (by
    intro k b hb
    apply hr b
    unfold actualExplicitMasterRegionPhysicalWordJan02 fixedDressedWord
      actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432
      actualOldConjugatedRotationWord432
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,hb⟩)))))
  have ht:=actualNumberDuhamelWordChartCoeffJan02 hg1 hg0
    (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _) (fun _ _ _=>rfl)
    p.numberTail (by
      intro a ha b hb
      apply hr b
      unfold actualExplicitMasterRegionPhysicalWordJan02 fixedDressedWord
        actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432
        actualOldNumberDuhamelWord432
      exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,ha,hb⟩)))
  -- Both transported records derive from the SAME originally
  -- numbered fixedDressedChoice on the literal base subtype.
  -- The below simplification is the structural pull tower on
  -- the fixed keep, not a numerical shape comparison.
  have hterm:(word z i).term=(word w i).term:=by
    unfold actualExplicitMasterRegionPhysicalWordJan02 fixedDressedWord
      actualOldDressedRegionWord432 actualOldDuhamelReadWordJoin432
    simp only [p,p',rot,rot'] at hc ht
    simpa [fixedDressedChoice,actualNumberConjugationChartJan02,
      actualNumberDuhamelChartJan02,actualNumberAdExpChartJan02,
      actualNumberAdStepChartJan02,actualNumberQuadChartJan02,
      pullNumberDuhamel,pullNumberAd,pullNumberStep,pullNumberQuad,
      hg1,hg0,actualFixedNewestGraphNumericReadJan02,actualFixedOlderGraphNumericReadJan02]
      using congrArg₂ (fun a b=>(a.1*b.1,a.2++b.2)) hc ht
  cases hz:word z i with
  | mk a ra=>
    cases hw:word w i with
    | mk b rb=>
      have hd:ra=rb:=by
        have h0:=actualExplicitMasterRegionPhysicalReadJan02 T prior Fm Vm regionOf readF readVs query
          j d Fc Vsc hFn hVn i z
        have h1:=actualExplicitMasterRegionPhysicalReadJan02 T prior Fm Vm regionOf readF readVs query
          j d Fc Vsc hFn hVn i w
        exact (by simpa [hz,hw] using h0.trans h1.symm)
      have h0:a=b:=by simpa [hz,hw] using hterm
      rw [h0,hd]

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
