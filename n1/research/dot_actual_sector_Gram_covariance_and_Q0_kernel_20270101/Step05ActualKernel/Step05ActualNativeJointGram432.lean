import Step05ActualNativeFineLinear432
import Step05ActualNativeJointP2Unified432
import Step05ActualNativeJointBondLinear432
import Step05ActualNativeJointNoiseQuadratic432
import Step05ActualNativeQuadraticGram432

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

abbrev RawTopNativeFineFaceColor432(N:ℕ+):=Site N.val×HistTwo×Fin 3
abbrev RawTopNativeJointRow432(N M:ℕ+):=
  (RawTopOrdinarySignedChannel432×RawTopNativeFineFaceColor432 N×Bool) ⊕ (Link M.val×Fin 3)

def rawTopNativeJointFineLinear432(N M:ℕ+):(RawTopOriginalJointTangent432 N M→ℝ)→ₗ[ℝ]RawTopPhysicalPotential432 N.val where
  toFun p:=rawTopOriginalJointFine432 N M p
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def rawTopNativeSignedLinear432(N:ℕ+)(cut center:RawTopOrdinaryCoordinate432 N)
    (h:RawTopOrdinarySignedChannel432):RawTopPhysicalPotential432 N.val→ₗ[ℝ]RawTopPhysicalPotential432 N.val where
  toFun:=rawTopOrdinarySignedPotential432 N cut center h
  map_add':=rawTopNativeSignedPotentialAdd432 N cut center h
  map_smul':=rawTopNativeSignedPotentialSMul432 N cut center h

def rawTopNativeP2RowLinear432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (k:RawTopNativeJointRow432 N M):Y→ₗ[ℝ]ℝ:=
  match k with
  | .inl (h,e,false)=>Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) •
      ((rawTopNativeFineLinearF432 N e).comp
        ((rawTopNativeSignedLinear432 N cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) h).comp
          (rawTopNativeJointFineLinear432 N M)))
  | .inl (h,e,true)=>Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) •
      ((rawTopNativeFineLinearE432 N steps row e (hcap e.2.1)).comp
        ((rawTopNativeSignedLinear432 N cut (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) h).comp
          (rawTopNativeJointFineLinear432 N M)))
  | .inr (e,c)=>Real.sqrt step.κ •
      rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c

def rawTopNativeP2ReadMatrix432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|)):
      Matrix (RawTopNativeJointRow432 N M) (RawTopOriginalJointTangent432 N M) ℝ:=
  fun k j=>rawTopNativeP2RowLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap k
    (Pi.single j 1)

theorem rawTopNativeP2ReadMatrixAction432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (p:Y)(k:RawTopNativeJointRow432 N M):
    (rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap*ᵥp) k=
      rawTopNativeP2RowLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap k p:=by
  classical
  let f:=rawTopNativeP2RowLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap k
  have heq:(∑j:RawTopOriginalJointTangent432 N M,p j • Pi.single j 1)=p:=by
    funext i
    cases i <;> simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,Fintype.sum_sum_type,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  unfold Matrix.mulVec dotProduct rawTopNativeP2ReadMatrix432
  change (∑j:RawTopOriginalJointTangent432 N M,f (Pi.single j 1)*p j)=f p
  calc
    _=f (∑j:RawTopOriginalJointTangent432 N M,p j • Pi.single j 1):=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
    _=f p:=congrArg f heq

theorem rawTopNativeP2ReadMatrixEnergy432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0≤row.cdfine)(hκ:0≤step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (p:Y):
    rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut p 0=
      rawTopFiniteQuadratic432
        (rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap) p:=by
  have hH:0<(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by positivity
  have h1:0≤(1:ℝ)/(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=div_nonneg (by norm_num) hH.le
  have hC:0≤row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=div_nonneg hcd hH.le
  have heq:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a):=
    he.mono fun a ha y=>(ha y).1
  unfold rawTopOriginalNativeJointP2_432
  dsimp only
  rw [rawTopNativeJointNoiseQuadratic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad ψ hψ0 hψ he hδ hsmall hQpos a b hδQ p]
  unfold rawTopFiniteQuadratic432
  simp_rw [rawTopNativeP2ReadMatrixAction432]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,rawTopNativeP2RowLinear432,LinearMap.smul_apply,LinearMap.comp_apply,
    rawTopNativeSignedLinear432,rawTopNativeJointFineLinear432,rawTopNativeFineLinearF432,rawTopNativeFineLinearE432]
  simp only [LinearMap.coe_mk,AddHom.coe_mk,smul_eq_mul,mul_pow,Real.sq_sqrt hC,Real.sq_sqrt h1,Real.sq_sqrt hκ]
  simp_rw [←rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ heq hδ hsmall hQpos]
  unfold rawTopOrdinaryFineP2_432 rawTopOrdinaryFineP2Channel432
  simp only [Fintype.sum_prod_type]
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  field_simp [hH.ne']
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ReadMatrixAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2ReadMatrixEnergy432
