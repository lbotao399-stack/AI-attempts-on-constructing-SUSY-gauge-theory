import ActualFirstRawDecodedBasedMeanGerm432
import ActualFirstProtectedJointMeanSmooth432

/-! Actual first shared-table raw compact predictor at the physical
flat MID input. Same original successful raw branch, true preliminary-
dressed IFT and normalized J-fold sample mean. Its derivative is
literally the original B1 protected reference rootedBond for any
physical input direction, before hard two-link composition. No fitted
matrix K1 or independent chosen DQ. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (P:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "V"=>Fin 3→ℝ
local notation "S"=>I→V
local notation "A0"=>ActualFrameInput N.val
local notation "E"=>A0×Z×Z
local notation "U0"=>(fun (_:Link N.val)=>(1:SU2))
local notation "Uf"=>actualOldPhysicalInsertedField432 U0

theorem actualFirstRawMeasuredFlatDQ432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hψY:∀ᶠ B in 𝓝 (actualOldBasedFlatBank432 (I:=I)),actualOldBasedFrameY432 B (ψ B)=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (A:A0)(i j:Fin 2):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G (Uf (t • A)) a b hδQ e) i j)
      (actualFrameLie (fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>A (l,c))) i j) 0:=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let zL:=fun t:ℝ=>ψ (actualFirstPhysicalBasedFlatBank432 N WL (t • A))
  let zR:=fun t:ℝ=>ψ (actualFirstPhysicalBasedFlatBank432 N WR (t • A))
  let vL:=actualFirstReferenceFrameVelocity432 N U0 WL 0 A
  let vR:=actualFirstReferenceFrameVelocity432 N U0 WR 0 A
  have hvL:HasDerivAt zL vL 0:=
    actualFirstBasedFlatPhysicalBranchVelocity432 N D.rootL D.lift D.σL A ψ hψ0 hψ hψY
  have hvR:HasDerivAt zR vR 0:=
    actualFirstBasedFlatPhysicalBranchVelocity432 N D.rootR D.lift D.σR A ψ hψ0 hψ hψY
  have hL0:zL 0=0:=by dsimp [zL];rw [zero_smul,actualFirstPhysicalBasedFlatBankZero432,hψ0]
  have hR0:zR 0=0:=by dsimp [zR];rw [zero_smul,actualFirstPhysicalBasedFlatBankZero432,hψ0]
  let M:=fun t:ℝ=>actualFirstProtectedJointMean432 N D (t • A,zL t,zR t)
  let v:=fun c=>actualFirstRecordRootedBondLinear432 D (fun l=>A (l,c))
  have hM0:M 0=1:=by
    dsimp [M]
    rw [zero_smul,hL0,hR0]
    exact actualFirstProtectedJointMeanZero432 N step.hL D
  have hM:∀i j,HasDerivAt (fun t=>M t i j) (actualFrameLie v i j) 0:=by
    intro i j
    let Q:=fun u:E=>actualFirstProtectedJointMean432 N D u i j
    have hD:HasFDerivAt Q (fderiv ℝ Q 0) 0:=
      ((actualFirstProtectedJointMeanSmooth432 N D i j).differentiable (by simp) 0).hasFDerivAt
    have hA:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const A
    have hC:=hA.prodMk (hvL.prodMk hvR)
    have ht0:((fun t:ℝ=>(t • A,zL t,zR t)) 0)=(0:E):=by simp [hL0,hR0]
    have hD':HasFDerivAt Q (fderiv ℝ Q 0) ((fun t:ℝ=>(t • A,zL t,zR t)) 0):=ht0 ▸ hD
    have ha:HasDerivAt (fun t=>M t i j) (fderiv ℝ Q 0 (A,vL,vR)) 0:=by
      have hh:=hD'.comp_hasDerivAt 0 hC
      simpa only [Function.comp_def,M,Q] using hh
    have hVL:HasDerivAt (fun t:ℝ=>t • vL) vL 0:=by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const vL
    have hVR:HasDerivAt (fun t:ℝ=>t • vR) vR 0:=by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const vR
    have hCL:=hA.prodMk (hVL.prodMk hVR)
    have h0:((fun t:ℝ=>(t • A,t • vL,t • vR)) 0)=(0:E):=by simp
    have hD'':HasFDerivAt Q (fderiv ℝ Q 0) ((fun t:ℝ=>(t • A,t • vL,t • vR)) 0):=h0 ▸ hD
    have hb:HasDerivAt (fun t=>actualOldFlatProtectedMean432 N D A t i j)
        (fderiv ℝ Q 0 (A,vL,vR)) 0:=by
      have hh:=hD''.comp_hasDerivAt 0 hCL
      have he:(Q∘(fun t:ℝ=>(t • A,t • vL,t • vR)))=(fun t=>actualOldFlatProtectedMean432 N D A t i j):=by
        funext t
        exact congrArg (fun M:Mat2=>M i j) (actualOldFlatProtectedMeanEq432 N D A t).symm
      rw [he] at hh
      exact hh
    have hc:=actualOldFlatProtectedMeanEntryTangent432 N D A i j
    rw [hb.unique hc] at ha
    exact ha
  have hNorm:=actualOldFlatMeanNormalizationTangent432 M v hM0 hM i j
  have hG:=actualFirstRawProtectedNormalizedMeanGerm432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember
  have hA:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have ht:Tendsto (fun t:ℝ=>t • A) (𝓝 0) (𝓝 (0:A0)):=by
    simpa only [zero_smul] using hA.continuousAt.tendsto
  change HasDerivAt (fun t:ℝ=>fundamental (rawPredictor432 G (Uf (t • A)) a b hδQ e) i j) (actualFrameLie v i j) 0
  apply hNorm.congr_of_eventuallyEq
  filter_upwards [ht.eventually hG] with t h
  exact congrArg (fun M:Mat2=>M i j) h

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredFlatDQ432
