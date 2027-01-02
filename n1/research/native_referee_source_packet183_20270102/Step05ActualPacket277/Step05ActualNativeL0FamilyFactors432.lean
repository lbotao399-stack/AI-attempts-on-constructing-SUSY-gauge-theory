import Step05ActualNativeRfinePfineFamilyLimit432
import Step05ActualNativeX0ActualFamilyLimit432
import Step05ActualNativeActualL0Weighted432
import Step05ActualNativeT0PowerPhysicalCellLimit432
import Step05ActualNativeGaugeJointProductEventuallyCauchy432
import Step05ActualNativeFineP3P4PhysicalLimit432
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
local instance l0FamN(n:ℕ):NeZero (NF n).val:=⟨(NF n).ne_zero⟩
local instance l0FamM(n:ℕ):NeZero (MC n).val:=⟨(MC n).ne_zero⟩
local instance l0FamMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n).val):=nativeCoarseMetric (MC n).val
local instance l0FamGaugeDecEq(n:ℕ):DecidableEq (RawTopNativeGaugeExpand432 step n):=Classical.decEq _
def rawTopNativeT0PowerFamily432(k:ℕ)(n:ℕ):Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeGaugeExpand432 step n) ℝ:=
  (rawTopOriginalT0432 (NF n) step)^k
theorem rawTopNativeT0PowerFamilyCauchy432(k:ℕ)(x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3):
    CauchySeq (rawTopNativeGaugeExpandEntry432 step (rawTopNativeT0PowerFamily432 step (k+1)) x y r s c d):=by
  obtain ⟨R,hR⟩:=rawTopNativeLiftedCoordinateListBound432 [x,y]
  exact rawTopNativeT0PowerPhysicalCellCauchy432 step k x y r s c d R (hR x (by simp)) (hR y (by simp))
theorem rawTopNativeRfinePfineFamilyCap432(ρ:ℝ)(hρ:0≤ρ)(n:ℕ):
    rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L) (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) ρ
      (rawTopNativeRfinePfineFamily432 step n) (24*Real.exp ρ):=by
  let a:=rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L
  let b:=rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L
  let f:=rawTopNativeFineSlotAnchor432 (NF n) (MC n) step.L
  let R:=rawTopOriginalRfine432 (NF n)
  let P:=rawTopOriginalPfine432 (NF n) (MC n)
  obtain ⟨hr,hc⟩:=rawTopNativeRfineWeightedRowsCols432 (NF n) (MC n) step.L rfl ρ hρ
  have hR:rawTopNativeRectCap432 f a ρ R (24*Real.exp ρ):=⟨by positivity,fun e=>(hr e).trans (by linarith [Real.exp_pos ρ]),hc⟩
  have hRt:=rawTopNativeRectCapTranspose432 f a ρ R _ hR
  have hP:=rawTopNativePfineWeightedCap432 (NF n) (MC n) step.L ρ
  simpa only [rawTopNativeRfinePfineFamily432, mul_one] using rawTopNativeRectCapProduct432 a f b ρ hρ Rᵀ P _ 1 hRt hP

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance l0FamDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (D:∀n:ℕ,RawTopNativeX0ExpansionData432 (I:=I) (TagA:=TagA) (TagB:=TagB) step n)
variable (δF δQ Cn rad:ℝ)
def rawTopNativeX0FamilyCapConst432(K S:ℕ)(ρ:ℝ):ℝ:=
  Real.sqrt (3*((Fintype.card I:ℝ)+(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2))*
    Real.exp ((ρ+1)*(S+K:ℝ))*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1+3*(step.L:ℝ)^4*nativeShellConstant 1)
theorem rawTopNativeX0ActualFamilyCap432
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K S:ℕ)
    (hSite:∀n i,(canonicalRoute ((D n).T.lift i)).length≤S)
    (hCert:∀ᶠ n:ℕ in atTop,RawTopNativeX0ExpansionCert432 step δF δQ Cn rad n (D n) K)
    (ρ:ℝ)(hρ:0≤ρ):
    ∀ᶠ n:ℕ in atTop,
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 (NF n) (MC n) step.L)
        (rawTopNativeJointAnchor432 (N:=NF n) (M:=MC n) step.L) ρ
        (rawTopNativeX0ExpansionMatrix432 step δF δQ Cn rad n (D n)) (rawTopNativeX0FamilyCapConst432 (I:=I) step K S ρ):=by
  filter_upwards [hCert] with n hn
  obtain ⟨ψ,hψ0,hψ,he⟩:=hn.center
  obtain ⟨hr,hc⟩:=rawTopNativeX0WeightedRowsCols432 (hNM:=rfl) (D n).T (D n).aD (D n).mD (D n).dD
    δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hn.path S (hSite n) hn.parent ρ hρ
  have hS0:0≤nativeShellConstant 1:=tsum_nonneg (fun _=>by positivity)
  refine ⟨by unfold rawTopNativeX0FamilyCapConst432;positivity,?_,?_⟩
  · intro i
    refine (hr i).trans ?_
    unfold rawTopNativeX0FamilyCapConst432
    exact mul_le_mul_of_nonneg_left (by linarith [show 0≤3*(step.L:ℝ)^4*nativeShellConstant 1 by positivity]) (by positivity)
  · intro j
    refine (hc j).trans ?_
    unfold rawTopNativeX0FamilyCapConst432
    exact mul_le_mul_of_nonneg_left (by linarith [show 0≤3*(4*(step.L:ℝ)^4+1)*nativeShellConstant 1 by positivity]) (by positivity)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PowerFamilyCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfinePfineFamilyCap432
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0ActualFamilyCap432
