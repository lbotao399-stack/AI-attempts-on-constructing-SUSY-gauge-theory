import ActualFirstRawMeasuredFlatDQ432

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

theorem actualFirstRawMeasuredFlatInputSmooth432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)(hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)
    (hψY:∀ᶠ B in 𝓝 (actualOldBasedFlatBank432 (I:=I)),actualOldBasedFrameY432 B (ψ B)=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d)
    (i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun v:A0=>fundamental (rawPredictor432 G (Uf v) a b hδQ e) i j) 0:=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let zL:=fun v:A0=>ψ (actualFirstPhysicalBasedFlatBank432 N WL v)
  let zR:=fun v:A0=>ψ (actualFirstPhysicalBasedFlatBank432 N WR v)
  have hBL:actualFirstPhysicalBasedFlatBank432 N WL 0=actualOldBasedFlatBank432:=actualFirstPhysicalBasedFlatBankZero432 N WL
  have hBR:actualFirstPhysicalBasedFlatBank432 N WR 0=actualOldBasedFlatBank432:=actualFirstPhysicalBasedFlatBankZero432 N WR
  have hL0:zL 0=0:=by dsimp [zL];rw [hBL,hψ0]
  have hR0:zR 0=0:=by dsimp [zR];rw [hBR,hψ0]
  have hL:ContDiffAt ℝ ⊤ zL 0:=by
    apply ContDiffAt.comp
    · simpa only [hBL] using hψ
    · exact (actualFirstPhysicalBasedFlatBankSmooth432 N WL).contDiffAt
  have hR:ContDiffAt ℝ ⊤ zR 0:=by
    apply ContDiffAt.comp
    · simpa only [hBR] using hψ
    · exact (actualFirstPhysicalBasedFlatBankSmooth432 N WR).contDiffAt
  let M:=fun v:A0=>actualFirstProtectedJointMean432 N D (v,zL v,zR v)
  have hM0:M 0=1:=by
    dsimp [M]
    rw [hL0,hR0]
    exact actualFirstProtectedJointMeanZero432 N step.hL D
  have hM(k l:Fin 2):ContDiffAt ℝ ⊤ (fun v=>M v k l) 0:=by
    have hP:ContDiffAt ℝ ⊤ (fun v:A0=>(v,zL v,zR v)) 0:=contDiffAt_id.prodMk (hL.prodMk hR)
    exact (actualFirstProtectedJointMeanSmooth432 N D k l).contDiffAt.comp _ hP
  have hNorm:=rawTopNativeRawMatrixNormalizeEntrySmooth432 (0:A0) M hM hM0 i j
  have hG:=actualFirstRawProtectedNormalizedMeanGerm432 (hNM:=hNM) P axialDecode member decode δF δQ Cn
    ψ hψ0 hUniq φ hφ0 hφ rad hUnique a b hδQ hδ hQ e hMember
  apply hNorm.congr_of_eventuallyEq
  filter_upwards [hG] with v h
  have hh:=congrArg (fun M:Mat2=>M i j) h
  change fundamental (rawPredictor432 G (Uf v) a b hδQ e) i j=actualFirstProtectedNormalizedMean432 (M v) i j at hh
  unfold actualFirstProtectedNormalizedMean432 at hh
  change fundamental (rawPredictor432 G (Uf v) a b hδQ e) i j=rawTopNativeRawMatrixNormalize432 (M v) i j
  simpa only [rawTopNativeRawMatrixNormalize432,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul] using hh

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMeasuredFlatInputSmooth432
