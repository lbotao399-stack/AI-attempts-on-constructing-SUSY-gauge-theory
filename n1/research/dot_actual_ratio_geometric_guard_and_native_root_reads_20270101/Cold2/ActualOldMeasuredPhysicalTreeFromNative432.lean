import ActualOldRemotePredictorRouteSelected432
import B7ActualOldOneForestSelectedPhysicalChart432

/-! Same exact old measured forest and remote selected mask.
The actual outer sampled rooted forest is the one entering S;
its genuine centered tag construction is supplied by hForest.
No caller-provided independent tree Boolean. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldOrdinaryForestMaskFromNative432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (tag:Site M.val→FrameOrder):
    actualOldOrdinaryForestTreeMask432 (N:=N)
      (actualOldNativeAuxiliaryForest432 L hL hNM tag)=
      actualOldPhysicalForestMask432 L hL hNM tag:=by
  funext e
  have h1:=actualOldOrdinaryForestTreeMask_iff432
    (actualOldNativeAuxiliaryForest432 L hL hNM tag) e
  have h2:=actualOldPhysicalForestMask_mem432 L hL hNM tag e
  have hiff:(actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hNM tag) e=true)↔
      actualOldPhysicalForestMask432 L hL hNM tag e=true:=by
    rw [h1,h2]
    rfl
  cases hA:actualOldOrdinaryForestTreeMask432 (actualOldNativeAuxiliaryForest432 L hL hNM tag) e <;>
    cases hB:actualOldPhysicalForestMask432 L hL hNM tag e <;>
    simp_all

variable {Read It:Type}[Fintype It][Nonempty It][DecidableEq It]
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read It)
local notation "s" => S.source.measured.template.common.gaugeStep
local notation "hNM" => S.source.measured.template.common.hNM

theorem actualOldMeasuredPhysicalTreeFromNative432
    (tag:Site M.val→FrameOrder)
    (hForest:S.source.measured.template.common.forest=
      actualOldNativeAuxiliaryForest432 s.L s.hL hNM tag):
    actualOldMeasuredPhysicalTree432 S=actualOldPhysicalForestMask432 s.L s.hL hNM tag:=by
  unfold actualOldMeasuredPhysicalTree432
  rw [hForest]
  exact actualOldOrdinaryForestMaskFromNative432 s.L s.hL hNM tag

end
end Step17Source.Occupied.Marked
