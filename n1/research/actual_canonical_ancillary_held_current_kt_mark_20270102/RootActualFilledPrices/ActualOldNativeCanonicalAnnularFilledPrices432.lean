import ActualOldNativeCanonicalHeldAffineDefinition432
import ActualOldNativeGenericFilledPrices432
import ActualOldNativeAllChannelHeldEnergyBank432
import OriginalActualAnnularAffineReserve851
import ActualOldNativeGeneratedOwnerSelectedCurrent432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix
open XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {N M:ℕ+}
local instance b1HeldEnergyN31CanonicalAnnularFilledPrices : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldEnergyM31CanonicalAnnularFilledPrices : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldEnergyMetric31CanonicalAnnularFilledPrices : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldEnergyNE31CanonicalAnnularFilledPrices : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1HeldEnergyAct31CanonicalAnnularFilledPrices : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _


local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen
local notation "rawL"=>actualOldNativeAllChannelRawL432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut
local notation "rawf"=>actualOldNativeAllChannelRawOffset432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ steps row v V cut



local notation "X0" h=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut Ubar h



open XuGap.ActualAnnularAffineReserve851
local notation "Xrow(" U "," h ")"=>actualOldNativeAllChannelMovingInput432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U h

local notation "selRow(" h "," b ")"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b


open XuGap.ActualGeneratedOwnerData851 XuGap.ActualOwnerEnergyExponential851
  XuGap.ActualCompulsoryOwnerFinal851

local notation "trueRow(" U "," h "," b ")"=> (match b with
  | .inl (f,i,c)=>trueFineResidual (Xrow(U,h)) f i c
  | .inr (e,c)=>trueNoiseResidual (Xrow(U,h)) e c)

def actualOldNativeFilledEqLeft432 {A:Type} {x y:A} (_:x=y):A:=x
noncomputable abbrev actualOldNativeCanonicalAnnularFilledData432 :=
  fun (g:ℝ) z =>
  let hEq:=@actualOldNativeCanonicalHeldAffineDefinition432 N M I inferInstance inferInstance inferInstance
    step hNM T V TagA TagB inferInstance inferInstance inferInstance inferInstance
    axialDecode member decode δF δQ Cn a β hδQ steps row v cut Seed sites r tag UF dchart cfrozen χfrozen g z
  let cur:H→IR→ℝ:=fun h b=>by
    first
    | exact actualOldNativeFilledEqLeft432 (hEq h b)
    | exact actualOldNativeFilledEqLeft432 (congrFun (congrFun hEq h) b)
  fun (U:Config N.val) (h:H) (b:IR)=>
    (selRow(h,b),trueRow(U,h,b),cur h b)
local notation "dataRow(" g "," z "," U "," h "," b ")" =>
  actualOldNativeCanonicalAnnularFilledData432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen g z U h b
noncomputable abbrev actualOldNativeCanonicalAnnularFilledCurrent432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (b:IR) =>
    let d:=dataRow(g,z,U,h,b)
    actualOldNativeGenericFilledCurrent432 d.1 d.2.1 d.2.2
noncomputable abbrev actualOldNativeCanonicalAnnularFilledCurrentSelected432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (b:IR) =>
    let d:=dataRow(g,z,U,h,b)
    actualOldNativeGenericFilledSelected432 d.1 d.2.1 d.2.2
noncomputable abbrev actualOldNativeCanonicalAnnularFilledPrices432 :=
  fun (g:ℝ) z (U:Config N.val) (h:H) (b:IR) =>
    let d:=dataRow(g,z,U,h,b)
    actualOldNativeGenericFilledPrices432 d.1 d.2.1 d.2.2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAnnularFilledCurrentSelected432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAnnularFilledPrices432
