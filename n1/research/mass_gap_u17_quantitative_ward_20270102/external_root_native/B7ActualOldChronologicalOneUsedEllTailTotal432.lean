import B7ActualOldChronologicalOneUsedEllTail432

/-! Fresh total-independent exact physical read projection
of the tracked original chronological fine/coarse ell tail.
The historical Total module is unavailable. The genuine
consumer uses these stored-link read functions independent
of its numerical chart. No numerical totalization or
legacy byte identity is asserted. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
noncomputable section
variable {N M:ℕ+}{Read J:Type}
  [Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common

def actualOldChronologicalFineTailReadTotal432
    (v:ActualPhysicalRowScalars)(cut:ℕ)
    (h:ActualFirstSignedChannel432)(p:RegisteredFace N.val)
    (q:{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
      actualOldNativeEllTail432 cut q.1 q.2}):Finset (Link N.val):=
  (actualOldNativeEllPairRead432 v.t v.rsel p q.val.1 q.val.2).image
    (actualOldOrdinarySignedNativeStored432 C.cutF h)

def actualOldChronologicalCoarseTailReadTotal432
    (v:ActualPhysicalRowScalars)(cut:ℕ)
    (h:ActualFirstSignedChannel432)(p:RegisteredFace M.val)
    (q:{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
      actualOldNativeEllTail432 (cut/C.gaugeStep.L) q.1 q.2}):Finset (Link M.val):=
  (actualOldNativeEllPairRead432 v.tc v.rsel p q.val.1 q.val.2).image
    (actualOldOrdinarySignedNativeStored432 C.cutC h)

end
end Step17Source.Occupied.Marked
