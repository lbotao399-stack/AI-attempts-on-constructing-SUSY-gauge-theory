import Step05ActualNativeL0ActualFamilyLimit432
import Step05ActualNativeActualQ0Weighted432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Topology
open Filter
set_option maxHeartbeats 2000000
variable (step:ActualOrdinaryHistoryStep)
local notation "NF" n=>rawTopNativeExpandFine432 step n
local notation "MC" n=>rawTopNativeExpandCoarse432 n
local instance l0ActualWeightN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance l0ActualWeightM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance l0ActualWeightMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local notation "η"=>rawTopNativeT0PhysicalSplitRate432 step/2
local notation "KT"=>rawTopNativeT0PhysicalSplitCap432 step
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance l0WeightDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
local notation "X0"=>fun n=>rawTopNativeX0ExpansionMatrix432 step δF δQ Cn rad n (D n)
theorem rawTopNativeActualL0ExpansionWeighted432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K S:ℕ)
    (hSite:∀n i,(canonicalRoute ((D n).T.lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K):
    ∀ᶠ n:ℕ in atTop,rawTopNativeRectCap432
      (rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L)
      (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L)
      (rawTopNativeL0WeightRate432 step) (rawTopNativeL0ExpansionMatrix432 step D δF δQ Cn rad n)
      (rawTopNativeL0WeightCap432 step S K (Fintype.card I)):=by
  filter_upwards [hCert] with n hn
  obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
  exact (rawTopNativeActualL0Weighted432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD δF δQ Cn rad ψ hψ0 hψ he hδ hsmall
    K hn.path S (hSite n) hn.parent 1 (by norm_num)).2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualL0ExpansionWeighted432
