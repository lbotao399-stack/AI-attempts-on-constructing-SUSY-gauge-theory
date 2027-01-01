import Step05ActualNativeCompletedQ0Positive432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeStationaryAugmentedReceiver432
import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeL0GaugeCompletionCore432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativeCompletedGramPositive432
import ActualOldUniformEllWeightedCover432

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
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


def rawTopNativeActualFinePair432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut:RawTopOrdinaryCoordinate432 N)(w v:RawTopOriginalJointTangent432 N M→ℝ):ℝ:=
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let Uw:=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M w)
  let Av:=fun h:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M v)
  ∑h:RawTopOrdinarySignedChannel432,∑e:RawTopNativeFineFaceColor432 N,
    ((row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      rawTopOrdinaryPhysicalFineTaylorF432 N (Uw h) e 1*rawTopOrdinaryPhysicalFineTaylorF432 N (Av h) e 1+
    (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      rawTopOrdinaryPhysicalFineTaylorE432 N steps row (Uw h) e 1*
      rawTopOrdinaryPhysicalFineTaylorE432 N steps row (Av h) e 1)

theorem rawTopNativeActualNormalFromDirectPair432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (B:RawTopPhysicalPotential432 M.val)(v:Y)
    (hPair:∀w:Y,rawTopNativeActualFinePair432 (step:=step) steps row cut w v+
      step.κ*∑e:Link M.val×Fin 3,
        rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 w*
        (rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 v-B e.1 e.2)=0):
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
    Q*ᵥv=step.κ • (Dᵀ*ᵥβ):=by
  intro Q D β
  let C:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
  have hQ:Q=Cᵀ*C:=rawTopNativeJointqGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap
  have hH:0<(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by positivity
  have hsqrt(a x y:ℝ)(ha:0≤a):Real.sqrt a*x*(Real.sqrt a*y)=a*x*y:=by
    calc
      _=(Real.sqrt a)^2*x*y:=by ring
      _=_:=by rw [Real.sq_sqrt ha]
  have hRead(w:Y):
      w⬝ᵥ(Q*ᵥv)=rawTopNativeActualFinePair432 (step:=step) steps row cut w v+
        step.κ*∑e:Link M.val×Fin 3,
          rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 w*
          rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 v:=by
    rw [hQ,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    unfold dotProduct C
    simp_rw [rawTopNativeP2ReadMatrixAction432]
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,rawTopNativeP2RowLinear432,LinearMap.smul_apply,LinearMap.comp_apply,
      rawTopNativeSignedLinear432,rawTopNativeJointFineLinear432,rawTopNativeFineLinearF432,rawTopNativeFineLinearE432]
    simp only [LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul]
    simp_rw [hsqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) _ _ (div_nonneg hcd.le hH.le),
      hsqrt ((1:ℝ)/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) _ _ (div_nonneg (by norm_num) hH.le),
      hsqrt step.κ _ _ hκ.le]
    unfold rawTopNativeActualFinePair432
    simp only [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib]
    simp_rw [Finset.mul_sum]
    ring_nf
  have h(w:Y):w⬝ᵥ(Q*ᵥv)=w⬝ᵥ(step.κ • (Dᵀ*ᵥβ)):=by
    have hh:=hPair w
    rw [hRead]
    rw [dotProduct_smul,smul_eq_mul,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    unfold dotProduct D β
    simp_rw [rawTopNativeBondReadMatrixAction432]
    simp_rw [mul_sub,Finset.sum_sub_distrib] at hh
    linarith only [hh]
  funext i
  have hh:=h (Pi.single i (1:ℝ))
  simpa [dotProduct,Pi.single_apply] using hh

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualNormalFromDirectPair432
