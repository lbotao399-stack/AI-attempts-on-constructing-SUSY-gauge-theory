import ActualOldReverseRawTaggedPredictor432
import ActualOldReverseHeldMovingInput432

/-! Direct raw predictor/likelihood on the SAME actual old reverse
Used chart. Qraw no longer an independent numerical field:
actual site and connector branch on literal Held.rawNative z.
Actual raw predictor complete geometry/strict branch receipts
are still explicit. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualOldReverseRawTaggedPredictor432
  ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "R" => ActualOldAllChannelInputRow432 N M
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (A0:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

def actualOldReverseHeldRawQ432(z:A0.used→ℝ):Config M.val:=
  rawPredictor432 G (A0.rawNative z) a b hδ

def actualOldReverseHeldRawLikelihood432(z:A0.used→ℝ)(key:ActualOldReverseLikelihoodKey432 M.val):ℝ:=
  rawReverseLikelihood432 G (A0.rawNative z) a b key

/-- Current generated raw numerical row and raw H1 likelihood
use the identical physical U and shared reference tag tuple.
No independently refitted raw Q or new normalized reference. -/
def actualOldReverseHeldTaggedMovingInput432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (V:Config M.val)(cutC:Paper.Lattice M)(cut:ℕ)(z:A0.used→ℝ)(h:H):
    Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
      (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val):=
  actualOldReverseHeldMovingInput432 A0 steps step row v V cutC
    (actualOldReverseHeldRawQ432 G A0 a b hδ) cut z h

end
end Step17Source.Occupied.Marked
