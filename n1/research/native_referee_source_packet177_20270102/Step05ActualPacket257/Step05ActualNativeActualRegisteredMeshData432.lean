import Step05ActualNativeOriginalDirectChildRebound432
import ActualOldNativeRawSharedSiteGeometry432

/-! The exact original ordinary finite mesh instantiated with the
same actual registered protected geometry, cut and radius. This
does not introduce a numeric emitter or fitted coefficient. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=I) (Order:=FrameOrder)
  (TagA:=TagA) (TagB:=TagB) (Box:=Fin 4→Fin step.L)
  (Edge:=ActualOldRawPatchEdge432 T.lift) (Face:=ActualOldRawPatchFace432 T.lift) step

def rawTopNativeOriginalRegisteredMesh432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (cutF:RawTopOrdinaryCoordinate432 N)(cutC:RawTopOrdinaryCoordinate432 M):Mesh:=by
  refine ⟨N,M,hNM,cutF,cutC,G,?_,rad,a,b,hδQ⟩
  rfl

end
end Step17Source.Occupied.Marked
