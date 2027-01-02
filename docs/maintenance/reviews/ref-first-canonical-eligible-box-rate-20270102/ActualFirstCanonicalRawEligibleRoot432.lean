import ActualFirstCanonicalLiveBoxProvider432
import ActualOldNativeRawSharedRectEligibleRoot432
import Step05ActualFirstRawMIDTaggedPredictor432

/-! Exact first canonical raw MID eligibility. Reuse the actual
strict complete rectangular every-order root source on the
literal same hard-induced MID U and canonical p=(2(J+3)L−1).
Cn scales with p; it is not a fixed before-L constant.
Source candidate (strict donor, this binding not yet replayed). -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable (N M:ℕ+)(cutN:Paper.Lattice N)(step:ActualOrdinaryHistoryStep)
  (hNM:N.val=step.L*M.val)(order:Site M.val→FrameOrder)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Rect"=>RawTopNativeStationaryRect432 step
local notation "Digits"=>ActualFirstVariableOffsetChoice step.L step.J
local notation "T"=>rawTopNativeStationaryTable432 step hNM order
local notation "P"=>rawTopNativeStationaryRadius432 step
local notation "p"=>2*P+1
local notation "decodeA"=>(fun (_:Site M.val)(x:Rect×FrameOrder)=>x)
local notation "member"=>(fun (_:Link M.val)(d:Digits)=>T.member d)
local notation "decodeB"=>(fun (_:Link M.val)(d:Digits)=>d)

def actualFirstCanonicalAxialC432 : ℝ:=16*(p:ℝ)

theorem actualFirstCanonicalAxialCLower432:
    4*(p:ℝ)≤actualFirstCanonicalAxialC432 step:=by
  unfold actualFirstCanonicalAxialC432
  nlinarith only [show (0:ℝ)≤(p:ℝ) by positivity]

/-- Generic strict raw complete rectangle geometry is precisely
this actual first raw MID geometry, not old physical raw fine. -/
theorem actualFirstCanonicalEligibleGeometrySame432(δF δQ Cn:ℝ):
    actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
      decodeA member decodeB δF δQ Cn=
    actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T
      decodeA member decodeB δF δQ Cn:=rfl

theorem actualFirstCanonicalRawEligibleRootForOrder432
    (δF δQ Cn:ℝ)(hCn:4*(p:ℝ)≤Cn)(U:Paper.GaugeField(N*2))
    (y:Site M.val)(o:FrameOrder):
    ∃a:Rect×FrameOrder,
      rawSiteEligible432
        (actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
          decodeA member decodeB δF δQ Cn)
        (actualFirstRawMIDConfig432 N cutN U) y a ∧ a.2=o:=by
  have hp:0<p:=by omega
  rw [actualFirstCanonicalEligibleGeometrySame432 N M step hNM order δF δQ Cn]
  exact actualOldNativeRawSharedEligibleRootForOrder432 (hNM:=hNM) T
    decodeA member decodeB δF δQ Cn p
    (firstCanonicalLiveBoxPatchEquiv432 step)
    (firstCanonicalLiveBoxPatchLift432 N M step hNM order)
    (actualFirstRawMIDConfig432 N cutN U) y hp hCn (fun a=>⟨a,rfl⟩) o

theorem actualFirstCanonicalRawEligibleRootExists432
    (δF δQ Cn:ℝ)(hCn:4*(p:ℝ)≤Cn)(U:Paper.GaugeField(N*2))(y:Site M.val):
    ∃a:Rect×FrameOrder,rawSiteEligible432
      (actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
        decodeA member decodeB δF δQ Cn)
      (actualFirstRawMIDConfig432 N cutN U) y a:=by
  obtain ⟨a,ha,_⟩:=actualFirstCanonicalRawEligibleRootForOrder432 N M cutN step hNM order
    δF δQ Cn hCn U y (Equiv.refl _)
  exact ⟨a,ha⟩

end
end Step17Source.Occupied.HardTwo
