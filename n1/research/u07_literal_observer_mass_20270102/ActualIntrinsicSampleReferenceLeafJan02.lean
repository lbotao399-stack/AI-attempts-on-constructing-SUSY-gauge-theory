import ActualIntrinsicCanonicalSampleCarrierJan02
import ActualIntrinsicStaticNativeLeafInputJan02

/-! The pre-sector immutable native leaf type is independent of
the newly sampled outer forest. Its reference sign/graph grammar
is at identity fields, and depends only on the fixed spin history,
step, cuts, eta/K/a and incoming measured graph. No numerical
coefficient or new key order is substituted. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{J TagA TagB Pad E K Ticket Mark:Type}
 [Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "FS"=>Slot N.val
local notation "NS"=>Slot M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable [LinearOrder FS][LinearOrder (SignedSlot FS)]
 [LinearOrder NS][LinearOrder (SignedSlot NS)]
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
local notation "T0"=>Sref.template
local notation "T1"=>(actualIntrinsicCanonicalSampleCarrierJan02 Sref sample).template
variable (prior:ExplicitGraphState N)(Wr:ActualOldResolvedWick432 N M Read)
variable (Dr Sr:PathMatrix NS NS)
variable (cut:ActualStageExponentKey Dr Sr E→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (R d ad bare tail:ℕ)
local notation "Leaf0"=>ActualIntrinsicStaticNativeLeafJan02 (Mark:=Mark) T0 prior Wr Dr Sr cut Kall Tall R d ad bare tail
local notation "Leaf1"=>ActualIntrinsicStaticNativeLeafJan02 (Mark:=Mark) T1 prior Wr Dr Sr cut Kall Tall R d ad bare tail

/-- No cast across a newly generated arbitrary Fintype: the
identity here follows from the literal reference grammar ignoring
the actual sampled forest field. -/
def actualIntrinsicSampleReferenceLeafJan02:Leaf0≃Leaf1:=Equiv.refl _

/-- Same original fixed physical rank/metadata lookup. Only
the downstream numeric actual W/graph and scalar shape map
is required; the inert region carrier itself has not moved. -/
theorem actualIntrinsicSampleReferenceLeafBitsJan02(l:Leaf0):
    actualIntrinsicNativeLeafBitsJan02 T1 prior Wr Dr Sr cut Kall Tall R d ad bare tail
      (actualIntrinsicSampleReferenceLeafJan02 Sref sample prior Wr Dr Sr cut Kall Tall R d ad bare tail l)=
    actualIntrinsicNativeLeafBitsJan02 T0 prior Wr Dr Sr cut Kall Tall R d ad bare tail l:=rfl

end
end Step17Source.Occupied.Marked
