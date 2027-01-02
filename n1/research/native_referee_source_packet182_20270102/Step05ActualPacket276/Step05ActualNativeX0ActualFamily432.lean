import Step05ActualNativeActualX0LiftedFrameColumn432
import Step05ActualNativeX0DescriptorBound432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Topology ContDiff
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (step:ActualOrdinaryHistoryStep)
local notation "N" n=>rawTopNativeExpandFine432 step n
local notation "M" n=>rawTopNativeExpandCoarse432 n
local instance xExpandN(n:ℕ):NeZero (N n).val:=⟨(N n).ne_zero⟩
local instance xExpandM(n:ℕ):NeZero (M n).val:=⟨(M n).ne_zero⟩
local instance xExpandDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
structure RawTopNativeX0ExpansionData432(n:ℕ) where
  T:ActualFirstSharedProtectedSiteTable432 (N n) (M n) step.L step.J (I:=I)
  aD:Site (M n).val→TagA→I×FrameOrder
  mD:Link (M n).val→TagB→I
  dD:Link (M n).val→(Fin step.J→Fin 4→Fin step.L)→TagB

variable (δF δQ Cn rad:ℝ)
def rawTopNativeX0ExpansionGeom432(n:ℕ)(d:RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n):=
  actualOldNativeRawSharedSiteGeometry432 (hNM:=show (N n).val=step.L*(M n).val from rfl) d.T d.aD d.mD d.dD δF δQ Cn
local notation "G[" n "," d "]"=>rawTopNativeX0ExpansionGeom432 step δF δQ Cn n d
def rawTopNativeX0ExpansionMatrix432(n:ℕ)(d:RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n):
    Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ:=
  rawTopOriginalX0432 (N n) (M n) G[n,d] rad step
def rawTopNativeX0ExpansionInput432(n:ℕ):=actualOldPhysicalInsertedField432 (fun (_:Link (N n).val)=>(1:SU2))
local notation "V[" n "]"=>rawTopNativeX0ExpansionInput432 step n

structure RawTopNativeX0ExpansionCert432(n:ℕ)(d:RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)(K:ℕ):Prop where
  center:∃ψ:Site (M n).val→ActualFrameInput (N n).val→(Fin 3→ℝ),
    (∀y,ψ y 0=0)∧(∀y,ContDiffAt ℝ ⊤ (ψ y) 0)∧
    (∀ᶠ a in 𝓝 (0:ActualFrameInput (N n).val),∀y,
      rawTopOriginalCenter432 G[n,d] rad (V[n] a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G[n,d] rad (V[n] a) y (rawTopOriginalCenter432 G[n,d] rad (V[n] a) y))
  path:∀y i j o,((G[n,d]).pairPath y i j o).length≤K
  parent:∀x:Site (N n).val,∃!j:I,(G[n,d]).site (rawTopOriginalJointParent432 (N n) (M n) step x) j=x
  member:∀e:Link (M n).val,∀d0:Fin step.J→Fin 4→Fin step.L,d.mD e (d.dD e d0)=d.T.member d0
end Step17Source.Occupied.Marked
