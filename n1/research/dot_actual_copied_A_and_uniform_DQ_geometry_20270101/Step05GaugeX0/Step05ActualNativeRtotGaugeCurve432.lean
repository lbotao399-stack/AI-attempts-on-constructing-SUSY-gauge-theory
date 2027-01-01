import Step05ActualNativeRawX0Action432
import Step05ReboundOriginalRtotCore432
import Step05ActualNativePureGaugeInput432
import Step05ActualNativeRawJointNoiseHomogeneous432
import Step05ReboundOriginalX0Core432
import Step05ActualNativeRawCenterFlatAllSites432
import ActualOldNativeRawPhysicalUniformMean432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldNativeChosenLogBasedMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432
import Step05ActualOriginalProtectedRootSmoothCore432


/-! Actual chosen compact log branch on complete inserted
physical input, not a freely supplied continuous log selection.
Uniform rawSiteOK persists, the actual h/c logs remain in a
single uniform weak chart and satisfy Y=0. The smooth IFT branch
must equal them locally by the same chart's injectivity. The
multivariate smoothness is on the original stored-link input. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ

def rawTopNativeGaugeAverage432(q:RawTopOriginalGaugeSite432 N→ℝ)(y:Site M.val)(c:Fin 3):ℝ:=
  (∑d:Fin step.J→(Fin 4→Fin step.L),q ((G).site y (rawTopOriginalCenterSample432 G y d),c))/
    (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)

theorem rawTopNativeRfineAction432(q:RawTopOriginalGaugeSite432 N→ℝ)(e:Link N.val×Fin 3):
    (rawTopOriginalRfine432 N *ᵥ q) e=q (e.1.1,e.2)-q (advance e.1.1 e.1.2,e.2):=by
  classical
  unfold Matrix.mulVec dotProduct rawTopOriginalRfine432
  rw [Fintype.sum_prod_type]
  simp [mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]

theorem rawTopNativeRtotFineAction432(q:RawTopOriginalGaugeSite432 N→ℝ)(e:Link N.val×Fin 3):
    (rawTopOriginalRtot432 N M G *ᵥ q) (.inl e)=q (e.1.1,e.2)-q (advance e.1.1 e.1.2,e.2):=
  rawTopNativeRfineAction432 q e

theorem rawTopNativeRtotFrameAction432(q:RawTopOriginalGaugeSite432 N→ℝ)(y:Site M.val)(c:Fin 3):
    (rawTopOriginalRtot432 N M G *ᵥ q) (.inr (y,c))=
      -rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c:=by
  classical
  unfold Matrix.mulVec dotProduct rawTopOriginalRtot432 rawTopNativeGaugeAverage432
  simp only
  have he:∀p:RawTopOriginalGaugeSite432 N,
      -(if c=p.2 then (∑d:Fin step.J→(Fin 4→Fin step.L),if (G).site y (rawTopOriginalCenterSample432 G y d)=p.1
        then (1:ℝ) else 0)/(Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ) else 0)*q p=
      -(∑d:Fin step.J→(Fin 4→Fin step.L),if (G).site y (rawTopOriginalCenterSample432 G y d)=p.1∧c=p.2 then q p else 0)/
       (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ):=by
    intro p
    by_cases h:c=p.2
    · simp only [h,if_true,and_true,neg_div,neg_mul,div_mul_eq_mul_div,Finset.sum_mul]
      congr 2
      apply Finset.sum_congr rfl
      intro d _
      split <;> simp_all
    · simp [h]
  simp_rw [he]
  rw [←Finset.sum_div,Finset.sum_neg_distrib,neg_div,Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro d _
  have hh:∀p:RawTopOriginalGaugeSite432 N,((G).site y (rawTopOriginalCenterSample432 G y d)=p.1∧c=p.2)↔
      p=((G).site y (rawTopOriginalCenterSample432 G y d),c):=by
    intro p
    cases p
    simp [eq_comm]
  simp_rw [hh]
  simp [Finset.sum_ite_eq',Finset.sum_ite_eq]

def rawTopNativeGaugeJointCurve432(q:RawTopOriginalGaugeSite432 N→ℝ)(s:ℝ):Y:=
  fun j=>match j with
    | .inl e=>rawTopNativeGaugeInput432 q s e
    | .inr (y,c)=>s*(-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q y c)

theorem rawTopNativeGaugeJointCurveZero432(q:RawTopOriginalGaugeSite432 N→ℝ):
    rawTopNativeGaugeJointCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q 0=0:=by
  funext j
  cases j <;> simp [rawTopNativeGaugeJointCurve432,rawTopNativeGaugeInputZero432]

theorem rawTopNativeGaugeJointCurveDeriv432(q:RawTopOriginalGaugeSite432 N→ℝ):
    HasDerivAt (rawTopNativeGaugeJointCurve432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q)
      (rawTopOriginalRtot432 N M G *ᵥ q) 0:=by
  apply hasDerivAt_pi.2
  intro j
  cases j with
  | inl e=>
    rw [rawTopNativeRtotFineAction432]
    exact hasDerivAt_pi.1 (rawTopNativeGaugeInputDeriv432 q) e
  | inr p=>
    rw [rawTopNativeRtotFrameAction432]
    simpa [rawTopNativeGaugeJointCurve432] using
      (hasDerivAt_id (𝕜:=ℝ) 0).mul_const (-rawTopNativeGaugeAverage432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q p.1 p.2)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfineAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRtotFrameAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeJointCurveDeriv432
