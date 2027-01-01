import Step05ActualNativeX0FlatResponse432
import Step05ActualNativeFrameResponseAllYEnergy432
import Step05ActualNativeGaugeCompletionEnergyReceiver432
import Step05ActualNativeFlatRootedDerivativeSplit432
import Step05ActualNativeCenterGeneralDerivative432
import Step05ActualNativeGaugeCenterDerivative432
import Step05ActualNativeColorQuaternionRead432
import Step05ActualNativeRawCenterFlatAllSitesCondition432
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



theorem rawTopNativeX0UniformEnergy432(rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(K:ℕ)
    (hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)(p:Y):
    rawTopNativeSqEnergy432 (rawTopOriginalX0432 N M G rad step*ᵥp)≤
      3*((Fintype.card I:ℝ)+(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2)*rawTopNativeSqEnergy432 p:=by
  let parent:=rawTopOriginalJointParent432 N M step
  let idx:=rawTopOriginalJointMember432 N M G step
  have hInj:Function.Injective (fun x=>(parent x,idx x)):=by
    intro x y h
    have hx:=rawTopOriginalJointMember_eq432 N M G step x (hParent x)
    have hy:=rawTopOriginalJointMember_eq432 N M G step y (hParent y)
    change (G).site (parent x) (idx x)=x at hx
    change (G).site (parent y) (idx y)=y at hy
    have hp:parent x=parent y:=congrArg Prod.fst h
    have hi:idx x=idx y:=congrArg Prod.snd h
    rw [←hx,←hy,hp,hi]
  let v:=fun ec:Link N.val×Fin 3=>p (.inl ec)
  let R:=fun c y i=>rawTopNativeFlatFrameResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v y i c
  let χ:=fun c y=>p (.inr (y,c))
  have hX:∀x:Site N.val,∀c:Fin 3,(rawTopOriginalX0432 N M G rad step*ᵥp) (x,c)=
      -χ c (parent x)-R c (parent x) (idx x)+
        (Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹*∑d:Fin step.J→(Fin 4→Fin step.L),R c (parent x) (rawTopOriginalCenterSample432 G (parent x) d):=
    fun x c=>rawTopNativeX0FlatResponse432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen p (x,c)
  let B:ℝ:=Fintype.card I
  let C:ℝ:=B*(K:ℝ)^2
  have hE(c:Fin 3):∑x:Site N.val,(rawTopOriginalX0432 N M G rad step*ᵥp) (x,c)^2≤
      3*(B*∑y:Site M.val,(χ c y)^2+(1+B)*C*∑e:Link N.val,(v (e,c))^2):=by
    have h:=rawTopNativeFrameResponseOutputEnergy432 parent idx hInj (rawTopOriginalCenterSample432 G) (R c) (χ c)
    simp_rw [div_eq_mul_inv,mul_comm _ ((Fintype.card (Fin step.J→(Fin 4→Fin step.L)):ℝ)⁻¹)] at h
    simp_rw [hX]
    have hR:=rawTopNativeFrameResponseAllYEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn v c K hLen
    have hR':∑y:Site M.val,∑i:I,(R c y i)^2≤C*∑e:Link N.val,(v (e,c))^2:=hR
    exact h.trans (by
      have hb:0≤1+B:=by unfold B;positivity
      have hh:=mul_le_mul_of_nonneg_left hR' hb
      rw [←mul_assoc] at hh
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hh) (by norm_num:0≤(3:ℝ)))
  unfold rawTopNativeSqEnergy432
  have he:(∑q:RawTopOriginalGaugeSite432 N,(rawTopOriginalX0432 N M G rad step*ᵥp) q^2)=
      ∑c:Fin 3,∑x:Site N.val,(rawTopOriginalX0432 N M G rad step*ᵥp) (x,c)^2:=by
    rw [Fintype.sum_prod_type (fun x:RawTopOriginalGaugeSite432 N=>(rawTopOriginalX0432 N M G rad step*ᵥp) x^2),Finset.sum_comm]
  rw [he,Fintype.sum_sum_type]
  refine (Finset.sum_le_sum (fun c _=>hE c)).trans ?_
  simp only [←Finset.mul_sum,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun c:Fin 3=>fun y:Site M.val=>(χ c y)^2),
    Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun c:Fin 3=>fun e:Link N.val=>(v (e,c))^2)]
  rw [←Fintype.sum_prod_type (fun ec:Site M.val×Fin 3=>(χ ec.2 ec.1)^2),
      ←Fintype.sum_prod_type (fun ec:Link N.val×Fin 3=>(v ec)^2)]
  have hf:0≤∑e:RawTopOriginalFineSlot432 N,(p (.inl e))^2:=by positivity
  have hc:0≤∑e:Site M.val×Fin 3,(p (.inr e))^2:=by positivity
  unfold B C χ v
  nlinarith [mul_nonneg (by positivity:(0:ℝ)≤(Fintype.card I:ℝ)) hf,
    mul_nonneg (by positivity:(0:ℝ)≤(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2) hc]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeX0UniformEnergy432
