import B7ActualOldOccupiedCompleteProtectedHeldFinite432

/-! Actual complete averaged post labels to their original
geometric orbit keys, including true improper path reversal.
The numeric source and pregraph physical orbit packet use
the SAME key. No graph re-selection based on numeric colors.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
noncomputable section
variable {M:ℕ+}{Read Key:Type}
variable (G:ActualStationaryHChannel→ℂ→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (S:ActualStationaryHChannel→ℂ→PathMatrix (Slot M) (Slot M))
variable (cut:Paper.Lattice M)(ω:ℂ)
variable (keyG:∀h w i j,(G h w).Path i j→Key)
variable (keyS:∀h w i j,(S h w).Path i j→Key)
local notation "D"=>actualOldOccupiedGlobalProtectedGraphAverage432 G ω
local notation "SL"=>actualOldOccupiedGlobalProtectedScalarAverage432 S cut ω

/-- Literal path orbit key of the full transformed color
tensor label. Improper adjoint uses actual reversed original
path endpoint pair; no new geometric root or support. -/
def actualOldOccupiedAveragedGraphOrbitKey432(i j:SpinSite M)(p:D.Path i j):Key:=by
  let h:=p.1
  let t:=actualOldProtectedPostRootTranslation432 (0:Paper.Lattice M) h
  let i':SpinSite M:=(actualStationaryHSpatialInv h t i.1,p.2.1)
  let j':SpinSite M:=(actualStationaryHSpatialInv h t j.1,p.2.2.1)
  by_cases hh:actualStationaryHImproper h
  · let q:(G h (star ω)).Path j' i':=by
      have q0:=p.2.2.2
      simpa [actualOldOccupiedGlobalProtectedGraphAverage432,actualOldProtectedPostGraphAverage432,
        actualOldProtectedPostChannelGraph432,actualStationarySpinSpatialPush,h,t,i',j',hh] using q0
    exact keyG h (star ω) j' i' q
  · let q:(G h ω).Path i' j':=by
      have q0:=p.2.2.2
      simpa [actualOldOccupiedGlobalProtectedGraphAverage432,actualOldProtectedPostGraphAverage432,
        actualOldProtectedPostChannelGraph432,actualStationarySpinSpatialPush,h,t,i',j',hh] using q0
    exact keyG h ω i' j' q

def actualOldOccupiedAveragedScalarOrbitKey432(i j:Slot M)(p:SL.Path i j):Key:=
  keyS p.1 ω (actualOldProtectedPostScalarPullSlot432 0 p.1 cut i)
    (actualOldProtectedPostScalarPullSlot432 0 p.1 cut j) p.2

end
end Step17Source.Occupied.Marked
