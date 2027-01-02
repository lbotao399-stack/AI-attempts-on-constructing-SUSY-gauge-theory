import Step05ActualNativeBasedPhysicalUniformReentry432
import Step05ActualNativeFixedRootedFrameFactor432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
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
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

/-! Same true fixed ambient branch and original rooted-min group
read, not a new minimizer. Exact identity near zero for every original
registered site and every actual stored member. -/
theorem rawTopNativeActualFixedBasedRootedPhysical432(ψ:ActualOldBasedMatrixBank432 I→FrameVec I)
    (hUniq:∀ᶠ p in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:FrameVec I)),
        actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432):
    let X:=RawTopPhysicalPotential432 N.val
    let z:=fun a:X=>ψ (rawTopNativeActualBasedBank432 r T.lift σ a)
    ∀ᶠ a:X in 𝓝 0, ∀i:I,
      rawRootedMin432 G (rawTopPhysicalRealFrame432 a 1) y i=
      (actualFrameExpGroup (fun c=>z a (T.r0,c)))⁻¹*
      actualFrameExpGroup (fun c=>z a (i,c))*
      signedTransport (rawTopPhysicalRealFrame432 a 1) r (actualOrderedLiftRoute σ (T.lift i)):=by
  intro X z
  let U0:Config N.val:=fun _=>1
  let C:X→L[ℝ]A:=LinearMap.toContinuousLinearMap {
    toFun:=fun a p=>a p.1 p.2
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }
  let F:X→Config N.val:=fun a=>rawTopPhysicalRealFrame432 a 1
  have he:F=(actualOldPhysicalInsertedField432 U0)∘C:=by
    funext a e
    simp [F,C,U0,rawTopPhysicalRealFrame432,actualOldPhysicalInsertedField432]
  have hc:Continuous F:=by rw [he];exact (actualOldPhysicalInsertedFieldContinuous432 U0).comp C.continuous
  have h0:F 0=U0:=by
    rw [he,Function.comp_apply,map_zero]
    exact actualOldPhysicalInsertedFieldZero432 U0
  have ht:Tendsto F (𝓝 (0:X)) (𝓝 U0):=by rw [←h0];exact hc.continuousAt
  have hOK:=ht.eventually (actualOldNativeRawSiteOKEventuallyFlat432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y hδ)
  have hz:=rawTopNativeActualBasedPhysicalUniformReentry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y ψ hUniq hδ hsmall
  filter_upwards [hOK,hz] with a ha hb
  intro i
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
  have hspec:=actualOldNativeRawBorelUniformThresholdSpec432
  obtain ⟨hsm,hερ,hBρ,hBπ⟩:=hspec.2.2.1 δF hδ.le hsmall
  have hu:=actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (F a) y hδ.le actualOldNativeRawBorelUniformRadius432 hερ hsm hBρ hBπ (hspec.2.2.2 I) ha
  have hmin:=actualOldNativeChosenLogBasedMin432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (F a) y hδ.le hsmall ha (B.h (F a)) (B.c (B.h (F a))) (B.hmin (F a)) (B.cmin (B.h (F a)))
  let aa:Site M.val→TagA:=fun _=>Classical.choice inferInstance
  have hmin':∀q,totalCost (actualOldOrderedCompactBasedPair432 (F a) Wt) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>z a (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 (F a) Wt) (fun _=>1/24) q:=by
    change z a=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T (F a) y at hb
    rw [hb]
    exact hmin
  have hread:=actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    aa (F a) y (z a) hmin' ha hu i
  rw [show rawSelectedFrame432 G (F a) aa y i=rawRootedMin432 G (F a) y i from by simp [rawSelectedFrame432,ha]] at hread
  rw [actualOldFrameExpGroupNegInv432] at hread
  rw [hread]
  unfold rawRoot432
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFixedBasedRootedPhysical432
