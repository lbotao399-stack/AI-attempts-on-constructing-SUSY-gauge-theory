import Step05ActualNativeFlatRootedReadCore432
import Step05ActualNativeSignedPathEnergy432
import Step05ActualNativeFiniteResponseEnergy432
import Step05ActualNativeGaugeRtotUniform432
import Step05ActualNativeSampleMeanEnergy432
import Step05ActualNativeRtotGaugeCurve432
import Step05ActualNativeHarmonicMeanZero432
import ActualOldNativeCenteredForestCoordinateCore432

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



theorem rawTopNativeFrameResponseAllYEnergy432(v:A)(c:Fin 3)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K):
    ∑y:Site M.val,∑i:I,(rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c)^2≤
      (Fintype.card I:ℝ)*(K:ℝ)^2*∑e:Link N.val,(v (e,c))^2:=by
  let p:=fun i j o=>actualOrderedLiftRoute o (T.lift j-T.lift i)
  have hp:∀y i j o,(G).pairPath y i j o=p i j o:=by intro y i j o;rfl
  let f:=fun y i j o=>sumSigned (fun e=>v (e,c)) ((G).site y i) (p i j o)
  have hF:∀i j o,∑y:Site M.val,(f y i j o)^2≤(K:ℝ)^2*∑e:Link N.val,(v (e,c))^2:=by
    intro i j o
    have hh:=rawTopNativeSignedPathAllYEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (fun e=>v (e,c)) i (p i j o)
    have y0:Nonempty (Site M.val):=inferInstance
    have h0:((p i j o).length:ℝ)≤(K:ℝ):=by
      exact_mod_cast hLen (Classical.choice y0) i j o
    exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h0 _) (by positivity))
  have hR:∀y i,rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c=
      -(∑j:I,∑o:FrameOrder,f y i j o)/((Fintype.card I:ℝ)*(Fintype.card FrameOrder:ℝ)):=by
    intro y i
    unfold rawTopNativeFlatFrameResponse432 frameResponse actualOldUniformReference432 f
    simp only [hp,←Finset.mul_sum]
    ring
  simp_rw [hR]
  have hh:=rawTopNativeResponseAverageEnergy432 f ((K:ℝ)^2*∑e:Link N.val,(v (e,c))^2) hF
  exact hh.trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameResponseAllYEnergy432
