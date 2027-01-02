import Step05ActualNativeX0ActualGaugeCellFineColumn432
import Step05ActualNativeJointLiftedCell432

/-! Two actual original physical periods with the same literal
registered lift and member table: the real selected flat X0 fine
column is exactly the same at fixed lifted gauge row and marked
fine link. No independent local matrix comparison is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M N' M':ℕ+}
local instance xCrossN:NeZero N.val:=⟨N.ne_zero⟩
local instance xCrossM:NeZero M.val:=⟨M.ne_zero⟩
local instance xCrossN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance xCrossM':NeZero M'.val:=⟨M'.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (T':ActualFirstSharedProtectedSiteTable432 N' M' step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance xCrossDraw:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (aD:Site M.val→TagA→I×FrameOrder)(mD:Link M.val→TagB→I)(dD:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (aD':Site M'.val→TagA→I×FrameOrder)(mD':Link M'.val→TagB→I)(dD':Link M'.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T aD mD dD δF δQ Cn
local notation "G'"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM') T' aD' mD' dD' δF δQ Cn
local notation "V"=>actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))
local notation "V'"=>actualOldPhysicalInsertedField432 (fun (_:Link N'.val)=>(1:SU2))

theorem rawTopNativeActualX0LiftedFrameColumn432(rad:ℝ)
    (ψ:Site M.val→ActualFrameInput N.val→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:ActualFrameInput N.val),∀y,
      rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (P:ℕ)(hP:2*P<M.val)(x y:LiftVector)(r:MidResidue step.L)(c d:Fin 3)
    (hx:∀i,|x i|≤(P:ℤ))(hy:∀i,|y i|≤(P:ℤ)):
    let E:=rawTopNativeGaugeCellEquiv432 (hNM:=hNM)
    rawTopOriginalX0432 N M G rad step
      (E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) x),r,c))
      (.inr (rawTopNativePeriodizeLiftSite432 (n:=M.val) y,d))=
      -(if x=y∧c=d then 1 else 0):=by
  classical
  intro E
  let q:=E.symm (toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) x),r,c)
  have h:=rawTopNativeX0ActualFrameColumn432 (hNM:=hNM) T aD mD dD δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen
    q.1 q.2 (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) d
  have hp:=rawTopNativeGaugeCellParent432 (hNM:=hNM) x r c
  change rawTopOriginalJointParent432 N M step q.1=_ at hp
  have hc:q.2=c:=rfl
  rw [hp,hc] at h
  have heq:(rawTopNativePeriodizeLiftSite432 (n:=M.val) x,c)=
      (rawTopNativePeriodizeLiftSite432 (n:=M.val) y,d)↔x=y∧c=d:=by
    constructor
    · intro hh
      exact ⟨rawTopNativeLiftSiteNoAlias432 P hP x y hx hy (congrArg Prod.fst hh),congrArg Prod.snd hh⟩
    · rintro ⟨rfl,rfl⟩;rfl
  rw [if_congr heq (by rfl) (by rfl)] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualX0LiftedFrameColumn432
