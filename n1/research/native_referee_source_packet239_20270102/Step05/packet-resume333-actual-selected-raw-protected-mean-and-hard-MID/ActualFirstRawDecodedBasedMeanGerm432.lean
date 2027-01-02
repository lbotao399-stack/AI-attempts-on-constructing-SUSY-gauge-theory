import ActualFirstRawBasedPhysicalBankRead432
import ActualFirstBasedFlatPhysicalBranchVelocity432
import Step05ActualNativeRawMatrixNormalizedCore432
import ActualOldRawPushWeightMean432
import ActualFirstSharedSiteBondRecordCore432
import ActualFirstProtectedConnectorMeanCore432
import ActualFirstProtectedNormalizeCore432

/-! Genuine original same physical raw predictor versus the literal
analytic protected based-frame model, on the actual first shared
site table and actual J-fold decoder. True raw good masks near flat
only, all actual draws kept, no independent selector or normalized
denominator. The exact D record supplies the same endpoint paths,
member and frame order used in the original reference DQ. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativePathEdit948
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
local notation "U0"=>(fun (_:Link N.val)=>(1:SU2))
local notation "Uf"=>actualOldPhysicalInsertedField432 U0

theorem actualFirstRawDecodedMatrixMean432(U:Config N.val)(a:Site M.val→TagA)(e:Link M.val):
    rawTopNativeRawMatrixMean432 G U a e=
      (1/(step.L:ℝ)^(4*step.J)) •
        ∑d:ActualFirstVariableOffsetChoice step.L step.J,
          fundamental (rawConnector432 G U a e (decode e d)):=by
  rw [←rawTopNativeRawMatrixMeanExact432]
  unfold rawBondAverage432 rawBondWeight432
  rw [actualOldRawPushWeightMean432]
  simp_rw [actualOldRawUniformOffsetWeight432,map_sum,map_smul,actualOldNativeRawQuaternionMatrixQVec432]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _=>rfl)

theorem actualFirstRawProtectedNormalizedMeanGerm432
    (ψ:F→Z)(hψ0:ψ actualOldBasedFlatBank432=0)
    (hUniq:∀ᶠ q in 𝓝 ((actualOldBasedFlatBank432 (I:=I)),(0:Z)),actualOldBasedFrameY432 q.1 q.2=0↔ψ q.1=q.2)
    (φ:S→V)(hφ0:φ 0=0)(hφ:ContDiffAt ℝ ⊤ φ 0)(rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)(hδ:0<δF)(hQ:0<δQ)(e:Link M.val)
    (hMember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=P.member d):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
    let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
    let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
    ∀ᶠ t:A0 in 𝓝 0,
      fundamental (rawPredictor432 G (Uf t) a b hδQ e)=
        actualFirstProtectedNormalizedMean432
          (actualFirstProtectedConnectorMean432 U0 D.rootL D.rootR D.lift D.σL D.σR t
            (ψ (actualFirstPhysicalBasedFlatBank432 N WL t))
            (ψ (actualFirstPhysicalBasedFlatBank432 N WR t)) D.r0 step.L step.J D.axis D.member):=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let Lpath:=fun i=>(G).rootPath e.1 i D.σL
  let Rpath:=fun i=>(G).rootPath (advance e.1 e.2) i D.σR
  have hLp:Lpath ((G).root e.1)=[]:=actualFirstRawSharedPreliminaryEmpty432 P axialDecode member decode δF δQ Cn e.1 D.σL
  have hRp:Rpath ((G).root (advance e.1 e.2))=[]:=actualFirstRawSharedPreliminaryEmpty432 P axialDecode member decode δF δQ Cn (advance e.1 e.2) D.σR
  have ht:Tendsto Uf (𝓝 (0:A0)) (𝓝 U0):=by
    simpa only [actualOldPhysicalInsertedFieldZero432] using (actualOldPhysicalInsertedFieldContinuous432 U0).continuousAt.tendsto (x:=0)
  filter_upwards [ht.eventually (rawTopNativeRawGoodIdentityGerm432 G a e hδ hQ),
    ht.eventually (actualFirstRawPhysicalBasedFrameGerm432 G ψ hψ0 hUniq φ hφ0 hφ rad hUnique e.1 Lpath hLp),
    ht.eventually (actualFirstRawPhysicalBasedFrameGerm432 G ψ hψ0 hUniq φ hφ0 hφ rad hUnique (advance e.1 e.2) Rpath hRp)] with t hGood hL hR
  have hBL:actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G e.1 Lpath (Uf t))=
      actualFirstPhysicalBasedFlatBank432 N WL t:=
    actualFirstRawBasedPhysicalBankRead432 P axialDecode member decode δF δQ Cn U0 t e.1 D.σL
  have hBR:actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G (advance e.1 e.2) Rpath (Uf t))=
      actualFirstPhysicalBasedFlatBank432 N WR t:=
    actualFirstRawBasedPhysicalBankRead432 P axialDecode member decode δF δQ Cn U0 t (advance e.1 e.2) D.σR
  let zL:=ψ (actualFirstPhysicalBasedFlatBank432 N WL t)
  let zR:=ψ (actualFirstPhysicalBasedFlatBank432 N WR t)
  have hMean:rawTopNativeRawMatrixMean432 G (Uf t) a e=
      actualFirstProtectedConnectorMean432 U0 D.rootL D.rootR D.lift D.σL D.σR t zL zR D.r0 step.L step.J D.axis D.member:=by
    rw [actualFirstRawDecodedMatrixMean432]
    unfold actualFirstProtectedConnectorMean432
    -- Same real uniform weight as literal complex scalar in analytic protected mean.
    rw [show (1/(step.L:ℝ)^(4*step.J)) • (∑d:ActualFirstVariableOffsetChoice step.L step.J,
          fundamental (rawConnector432 G (Uf t) a e (decode e d)))=
        (1/(step.L:ℂ)^(4*step.J)) • (∑d:ActualFirstVariableOffsetChoice step.L step.J,
          fundamental (rawConnector432 G (Uf t) a e (decode e d))) by
       ext i j
       simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
       push_cast
       rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [show rawConnector432 G (Uf t) a e (decode e d)=
        rawRootedMin432 G (Uf t) e.1 (P.member d)*
        signedTransport (Uf t) (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset step.L step.J d)))
          (List.replicate step.L (.inl D.axis))*
        (rawRootedMin432 G (Uf t) (advance e.1 e.2) (P.member d))⁻¹ by
      unfold rawConnector432 rawSelectedFrame432
      rw [if_pos hGood.1,if_pos hGood.2.1]
      change rawRootedMin432 G (Uf t) e.1 (member e (decode e d))*
        signedTransport (Uf t) (endSigned D.rootL (canonicalRoute (P.lift (member e (decode e d)))))
          (List.replicate step.L (.inl D.axis))*
          (rawRootedMin432 G (Uf t) (advance e.1 e.2) (member e (decode e d)))⁻¹=_
      rw [hMember d,P.memberLift]]
    have hLF:fundamental (rawRootedMin432 G (Uf t) e.1 (P.member d))=
        actualFirstProtectedRootFrameMatrix432 U0 D.rootL D.lift D.σL t zL D.r0 (D.member d):=by
      rw [hL (P.member d),hBL]
      unfold actualFirstRawDressedPrelim432
      rw [actualFirstRawSharedPreliminaryRoot432]
      unfold actualFirstProtectedRootFrameMatrix432
      simp only [fund_mul,←actualOldFrameExpGroupNegInv432,actualFrameExpGroupMatrix,rawTopNativeRawInsertedPathGroup432,actualFramePathGroupRead432]
      rfl
    have hRF:fundamental ((rawRootedMin432 G (Uf t) (advance e.1 e.2) (P.member d))⁻¹)=
        actualFirstProtectedRootFrameInverse432 U0 D.rootR D.lift D.σR t zR D.r0 (D.member d):=by
      rw [hR (P.member d),hBR,mul_inv_rev,mul_inv_rev,inv_inv]
      unfold actualFirstRawDressedPrelim432
      rw [actualFirstRawSharedPreliminaryRoot432,←actualFirstRawTransportReverse432]
      unfold actualFirstProtectedRootFrameInverse432
      simp only [fund_mul,←actualOldFrameExpGroupNegInv432,actualFrameExpGroupMatrix,rawTopNativeRawInsertedPathGroup432,actualFramePathGroupRead432]
      rw [Matrix.mul_assoc]
      rfl
    rw [fund_mul,fund_mul,hLF,hRF,rawTopNativeRawInsertedPathGroup432,actualFramePathGroupRead432]
  rw [rawTopNativeRawMatrixNormalizedExact432 G (Uf t) a b hδQ e hGood.2.2,hMean]
  let Q:=actualFirstProtectedConnectorMean432 U0 D.rootL D.rootR D.lift D.σL D.σR t zL zR D.r0 step.L step.J D.axis D.member
  change rawTopNativeRawMatrixNormalize432 Q=actualFirstProtectedNormalizedMean432 Q
  unfold rawTopNativeRawMatrixNormalize432 actualFirstProtectedNormalizedMean432
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,smul_eq_mul]


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawDecodedMatrixMean432
#print axioms Step17Source.Occupied.Marked.actualFirstRawProtectedNormalizedMeanGerm432
