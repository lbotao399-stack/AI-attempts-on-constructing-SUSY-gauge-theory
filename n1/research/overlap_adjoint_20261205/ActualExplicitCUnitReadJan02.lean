import ActualCProtectedOuterHeldJan02

/-! Same numerical value of the original actual C2/C3/C4
unit on its declared direct stored-link read. C2 uses the
tracked literal chronological record; the C3/C4 original
alias expansion receipt remains explicit if unavailable.
Source candidate. -/
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualFreshCBasedNumericalValueJan02 {d:ℕ}
    (G:ActualFreshCRecordGeometry N d)(U:Paper.GaugeField N)
    (j:Fin d)(c:Fin 3):ℂ:=
  actualStationaryBasedValue U G.root ⟨G.route j,.face (G.plane j).val.1 (G.plane j).val.2,1⟩ c

theorem actualFreshCBasedNumericalReadEqJan02{d:ℕ}
    (cut:Paper.Lattice N)(G:ActualFreshCRecordGeometry N d)
    (U U':Config N.val)
    (h:∀e∈actualFreshCNumerical cut G,U e=U' e)
    (j:Fin d)(c:Fin 3):
    actualFreshCBasedNumericalValueJan02 G (actualNativeFieldToPaper N cut U) j c=
      actualFreshCBasedNumericalValueJan02 G (actualNativeFieldToPaper N cut U') j c:=by
  unfold actualFreshCBasedNumericalValueJan02 actualStationaryBasedValue
  congr 2
  apply actualOccupiedPaperTransportReads432
  intro e he
  have hm:((siteEquiv N cut).symm e.1,e.2)∈actualFreshCNumerical cut G:=by
    unfold actualFreshCNumerical actualCGuardReadLinks
    apply Finset.mem_image.mpr
    refine ⟨e,List.mem_toFinset.mpr ?_,rfl⟩
    unfold actualFreshCBasedReads
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,he⟩
  rw [←Equiv.apply_symm_apply (siteEquiv N cut) e.1,
    actualNativeFieldToPaper_reindex,actualNativeFieldToPaper_reindex,h _ hm]

theorem actualFreshC2OriginalUnitReadEqJan02
    (cut:Paper.Lattice N)(R:ActualOldLoopC2Record432 N)
    (U U':Config N.val)
    (h:∀e∈actualFreshCNumerical cut (actualFreshC2Geometry R),U e=U' e):
    actualOldLoopC2Value432 R (actualNativeFieldToPaper N cut U)=
      actualOldLoopC2Value432 R (actualNativeFieldToPaper N cut U'):=by
  unfold actualOldLoopC2Value432
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg₂ (·*·)
    (actualFreshCBasedNumericalReadEqJan02 cut (actualFreshC2Geometry R) U U' h 0 c)
    (actualFreshCBasedNumericalReadEqJan02 cut (actualFreshC2Geometry R) U U' h 1 c)

/-- Literal coefficient/tint expansion of original chronological
C3/C4 records. The recorded tint is never replaced by a new color
sum or by one averaged physical value. -/
def actualFreshC3RecordUnitJan02(R:ActualOrdinaryClassicalC3Record N)(U:Paper.GaugeField N):ℂ:=
  (R.coeff:ℂ)*∑cs:Fin 3→Fin 3,(R.tint cs:ℂ)*
    ∏j:Fin 3,actualFreshCBasedNumericalValueJan02 (actualFreshC3Geometry R) U j (cs j)
def actualFreshC4RecordUnitJan02(R:ActualOrdinaryClassicalC4Record N)(U:Paper.GaugeField N):ℂ:=
  (R.coeff:ℂ)*∑cs:Fin 4→Fin 3,(R.tint cs:ℂ)*
    ∏j:Fin 4,actualFreshCBasedNumericalValueJan02 (actualFreshC4Geometry R) U j (cs j)

theorem actualFreshCRecordUnitReadEqJan02
    (cut:Paper.Lattice N)(R:ActualCScalarRecord N)
    (U U':Config N.val)
    (h:∀e∈actualFreshCNumerical cut (actualCScalarFreshGeometry R),U e=U' e)
    (h3:∀r:ActualOrdinaryClassicalC3Record N,∀W,actualOldPriorC3UnitValue432 r W=actualFreshC3RecordUnitJan02 r W)
    (h4:∀r:ActualOrdinaryClassicalC4Record N,∀W,actualOldPriorC4UnitValue432 r W=actualFreshC4RecordUnitJan02 r W):
    actualCOuterUnitValue R (actualNativeFieldToPaper N cut U)=
      actualCOuterUnitValue R (actualNativeFieldToPaper N cut U'):=by
  rcases R with r|⟨r|r⟩
  · exact actualFreshC2OriginalUnitReadEqJan02 cut r U U' h
  · unfold actualCOuterUnitValue
    rw [h3,h3]
    unfold actualFreshC3RecordUnitJan02
    congr 1
    apply Finset.sum_congr rfl
    intro cs _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact actualFreshCBasedNumericalReadEqJan02 cut (actualFreshC3Geometry r) U U' h j (cs j)
  · unfold actualCOuterUnitValue
    rw [h4,h4]
    unfold actualFreshC4RecordUnitJan02
    congr 1
    apply Finset.sum_congr rfl
    intro cs _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact actualFreshCBasedNumericalReadEqJan02 cut (actualFreshC4Geometry r) U U' h j (cs j)

end
end Step17Source.Occupied.ExplicitRawC234Jan02
