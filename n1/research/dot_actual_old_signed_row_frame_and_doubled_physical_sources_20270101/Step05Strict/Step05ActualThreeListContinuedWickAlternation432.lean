import Step05ActualWickSameSideAlternation432

/-! Literal original same-side continuedPair, cross-side order
unchanged. The actual formal signed Wick value alternates inside each
of its three physical lists only. Physical pair h^-2 normalization
also preserves skew. -/
noncomputable section
namespace OriginalOffcapInheritedThreeListPair948
variable {ι:Type*}
inductive ActualList | raw | inherited | comparison deriving DecidableEq
variable (side : ι → ActualList)
noncomputable def continuedPair (c : ι → ι → ℂ) (i j : ι) : ℂ :=
  if side i = side j then (c i j - c j i) / 2 else c i j
end OriginalOffcapInheritedThreeListPair948

namespace OriginalActualThreeListArgumentMatrices948
def actualSide : ActualSlots f → OriginalOffcapInheritedThreeListPair948.ActualList
  | .inl _ => .raw
  | .inr (.inl _) => .inherited
  | .inr (.inr _) => .comparison
end OriginalActualThreeListArgumentMatrices948

namespace Step17Source.Occupied.Marked
open OriginalOffcapInheritedThreeListPair948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
variable {f:Type*}[DecidableEq f]

def actualThreeListFormalPair432 (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (i j:ActualSlots f):ℂ:=
  continuedPair actualSide c i j/(h:ℂ)^2

theorem actualThreeListFormalPairSkew432 (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (i j:ActualSlots f)(hs:actualSide i=actualSide j):
    actualThreeListFormalPair432 c h i j+actualThreeListFormalPair432 c h j i=0:=by
  simp [actualThreeListFormalPair432,continuedPair,hs,←add_div]

theorem actualThreeListFormalPairDiagonal432 (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (i:ActualSlots f):actualThreeListFormalPair432 c h i i=0:=by
  simp [actualThreeListFormalPair432,continuedPair]

def actualThreeListFormalWick432 (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (l:List (ActualSlots f)):ExteriorAlgebra ℂ (ActualSlots f→₀ℂ):=
  actualWickState (signedBasis _) (signedContraction _ (actualThreeListFormalPair432 c h)) l

theorem actualThreeListFormalWickSameSideSwap432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (pre l:List (ActualSlots f))(i j:ActualSlots f)(hs:actualSide i=actualSide j):
    actualThreeListFormalWick432 c h (pre++i::j::l)=
      -actualThreeListFormalWick432 c h (pre++j::i::l):=by
  unfold actualThreeListFormalWick432
  apply actualWickStateAdjacentSwapPrefix432
  rw [actualSignedContractionRead,actualSignedContractionRead]
  exact actualThreeListFormalPairSkew432 c h i j hs

theorem actualThreeListFormalWickRepeated432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (pre l:List (ActualSlots f))(i:ActualSlots f):
    actualThreeListFormalWick432 c h (pre++i::i::l)=0:=by
  unfold actualThreeListFormalWick432
  apply actualWickStateRepeatedAdjacent432
  rw [actualSignedContractionRead,actualThreeListFormalPairDiagonal432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualThreeListFormalWickSameSideSwap432
#print axioms Step17Source.Occupied.Marked.actualThreeListFormalWickRepeated432
