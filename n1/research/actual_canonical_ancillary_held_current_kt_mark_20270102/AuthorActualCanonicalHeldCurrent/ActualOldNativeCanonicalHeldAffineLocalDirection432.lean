import ActualOldNativeGenericSelectedHeldLocal432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeLocalReadRestrictionCore432
import ActualOldNativeCanonicalSelectedRawProjections432
import ActualOldNativeCanonicalHeldAffineDefinition432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31LocalDirection : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31LocalDirection : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31LocalDirection : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31LocalDirection : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps

variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local instance b1HeldEnergyAct31LocalDirection : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut

-- Read the left side of the exact compiler-generated equality.
-- The result is definitionally its actual declared term, never a
-- replacement field or selected row. This avoids elaborating the
-- same enormous dependent current application a second time.
def actualOldNativeHeldEqLeft432 {A:Type} {x y:A} (_:x=y):A:=x

-- The original source specialization is inferred directly as an
-- abbreviation of an already proven abstract finite algebra theorem;
-- no repeated giant dependent theorem statement is elaborated.
noncomputable abbrev actualOldNativeCanonicalHeldAffineLocalDirection432 :=
  fun (g:ℝ) z =>
  let A:=AA
  let W:=Win
  let frozen:=af
  let sel:=actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag
  let hEq:=@actualOldNativeCanonicalHeldAffineDefinition432 N M I inferInstance inferInstance inferInstance
    step hNM T V TagA TagB inferInstance inferInstance inferInstance inferInstance
    axialDecode member decode δF δQ Cn a β hδQ steps row v cut Seed sites r tag UF dchart cfrozen χfrozen g z
  let cur:H→IR→ℝ:=fun h b=>by
    first
    | exact actualOldNativeHeldEqLeft432 (hEq h b)
    | exact actualOldNativeHeldEqLeft432 (congrFun (congrFun hEq h) b)
  let a0:=fun q:ActualOldOrdinaryNativeCol432 N=>actualHeldCoordinate W A g z q
  let hp:=actualOldNativeCanonicalSelectedRawProjections432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
  fun h:H=>fun b:IR=>
    actualOldNativeGenericSelectedHeldLocal432 (fun q:ActualOldOrdinaryNativeCol432 N=>q.1) a0 frozen
      (fun r:H×IR=>sel r.1 r.2) (fun r:H×IR=>cur r.1 r.2) A.f rawf A.L rawL
      (fun r=>by
        first
        | exact hEq r.1 r.2
        | exact congrFun (congrFun hEq r.1) r.2)
      (fun r=>by exact congrFun hp.2 r)
      (fun r q=>by exact congrFun (congrFun hp.1 r) q)
      (h,b)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldAffineLocalDirection432
