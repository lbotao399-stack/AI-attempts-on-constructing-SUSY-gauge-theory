import ActualOldNativeRawLocalTreeColorIntegerChange432
/-! Exact matrix action of the actual all-color integral tree slice
coordinate change. Reindexing keeps the physical color label. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
variable (tag tag₂:Site M.val→FrameOrder)
local notation "F₁" => RawLocalFreeEdge432 step hn tag
local notation "F₂" => RawLocalFreeEdge432 step hn tag₂
local notation "C₁" => actualOldRawLocalFreeColor432 step hn tag
local instance : Fintype F₁:=Fintype.ofFinite _
local instance : Fintype F₂:=Fintype.ofFinite _
local instance : DecidableEq F₁:=Classical.decEq _
local instance : DecidableEq F₂:=Classical.decEq _
theorem actualOldRawLocalTreeColorMatrixAction432(e:F₁≃F₂)(a:C₁→ℝ)(i:C₁):
    (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℝ e *ᵥ a) i=
      actualOldRawLocalTreeColorChange432 step hn tag tag₂ a (e i.1,i.2):=by
  unfold actualOldRawLocalTreeColorChangeMatrix432
  rw [LinearMap.toMatrix'_mulVec]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorMatrixAction432
