import Step05ActualFirstHeldRawMIDMeasurable432
import ActualOldReverseRawPredictorLikelihoodMeasurable432

/-! Actual first tagged raw Q/H1 Borel reentry through the same
physical MID=both stored hard halves, same used chart. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
open MeasureTheory
variable {N M:ℕ+}{I R P:Type}[Fintype I][DecidableEq I][Fintype R]
  [Fintype P][Nonempty P][DecidableEq P]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "X" => Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K)
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L J:ℕ)(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=P))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→P×FrameOrder)
variable (member:Link M.val→TagB→P)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)


local notation "G" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)
variable (hUnique:∀(y:Site M.val)(U:Config N.val),rawSiteOK432 G U y→∀f:P→SU2,
  (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

include hUnique in
theorem actualFirstHeldRawTaggedQMeasurable432:
    Measurable (fun z:A.used→ℝ=>actualFirstRawTaggedNoise432 N M L J cutN T hL hNM
      axialDecode member decode δF δQ Cn (A.rawFine z) a b hδ) :=
  (rawPredictorMeasurable432 G hUnique a b hδ).comp (actualFirstHeldRawMIDMeasurable432 A cutN)

include hUnique in
theorem actualFirstHeldRawTaggedLikelihoodMeasurable432(t:ActualReferenceTag M):
    Measurable (fun z:A.used→ℝ=>actualFirstHeldRawTaggedLikelihood432 A L J cutN
      T hL hNM axialDecode member decode δF δQ Cn a b z t) := by
  cases t with
  | tree y=>exact measurable_const
  | frame y=>
    exact (rawReverseLikelihoodMeasurable432 G hUnique a b (y,none)).comp
      (actualFirstHeldRawMIDMeasurable432 A cutN)
  | connector y i=>
    exact (rawReverseLikelihoodMeasurable432 G hUnique a b (y,some i)).comp
      (actualFirstHeldRawMIDMeasurable432 A cutN)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHeldRawTaggedQMeasurable432
