import Step05ActualNativeActualQ0Weighted432
import Step05ActualNativeRectCapSpectral432
import Step05ActualNativeCompletedQ0UniformReceiver432
import OriginalActualResolventExponential851

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualNativeInverseShell851
open XuGap.ActualResolventExponential851 XuGap.ActualPrincipalPathPower851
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
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance actualq0uniformresolventMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


def rawTopNativePhysicalQ0EnergyBound432(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(K cardI:ℕ):ℝ:=
  let η:=min (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
  let K0:=rawTopNativePhysicalFixedCellB432 step/η
  let BX:=3*((cardI:ℝ)+(1+(cardI:ℝ))*(cardI:ℝ)*(K:ℝ)^2)
  max ((2+4*17*(step.L:ℝ)^4*(544+2*BX))*K0) (4*17*(step.L:ℝ)^4)

theorem rawTopNativeActualQ0UniformResolvent432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (K:ℕ)(hLen:∀y i j o,((G).pairPath y i j o).length≤K)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut:RawTopOrdinaryCoordinate432 N)(hcd:0<row.cdfine)(hκ:0<step.κ):
    let ηL:=rawTopNativeL0WeightRate432 step
    let ηE:=actualOldHistUniformContourWidth432 J κmin row/8
    let σ:=min ηL ηE
    let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
    let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card I)
    let E:=rawTopNativePhysicalQ0EnergyBound432 step row K (Fintype.card I)
    let m:=(1+E)⁻¹
    let U:=C+2
    let q:=(U-m)/U
    let W:=1+C/U
    let γ:=splitRate σ W q
    let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let Cinv:=U⁻¹*splitConstant σ W q
    0<γ∧0≤Cinv∧∀i j:RawTopOriginalJointTangent432 N M,|(Q0⁻¹) i j|≤
      Cinv*Real.exp (-γ*dist (a0 i) (a0 j)):=by
  classical
  intro ηL ηE σ a0 C E m U q W γ Q0 Cinv
  let BX:=3*((Fintype.card I:ℝ)+(1+(Fintype.card I:ℝ))*(Fintype.card I:ℝ)*(K:ℝ)^2)
  have hBX:0≤BX:=by unfold BX;positivity
  have hQ:Q0.PosDef:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd hκ hcap hMember hParent
  have hEnergy(p:Y):rawTopNativeSqEnergy432 p≤E*(p⬝ᵥ(Q0*ᵥp)):=
    rawTopNativeCompletedQ0UniformReceiver432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos hMember hParent steps row cut hcd hκ hcap BX hBX
      (rawTopNativeX0UniformEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad ψ hψ0 hψ he hδ hsmall K hLen hParent) p
  have hL:(0:ℝ)<step.L:=by exact_mod_cast step.hL
  have hE:0<E:=by unfold E rawTopNativePhysicalQ0EnergyBound432;exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hm:0<m:=by unfold m;positivity
  have hm1:m≤1:=by unfold m;exact inv_le_one_of_one_le₀ (by linarith)
  have hLower:(Q0-m•(1:Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalJointTangent432 N M) ℝ)).PosSemidef:=
    rawTopNativeEnergyUniformSpectralFloor432 Q0 (1+E) hQ.isHermitian (by linarith) (fun p=>by
      have v0:0≤p⬝ᵥ(Q0*ᵥp):=by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg p
      exact (hEnergy p).trans (mul_le_mul_of_nonneg_right (by linarith) v0))
  obtain ⟨hσ,hC⟩:=rawTopNativeActualQ0Weighted432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    hMember S hSite hParent K hLen J steps hA hJ κmin hmin hκmin row hRow hcap cut hcd.le hκ.le
  have hU:0<U:=by unfold U;linarith [hC.1]
  have hmU:m<U:=by unfold U;linarith [hC.1]
  have hHi:(U•(1:Matrix (RawTopOriginalJointTangent432 N M) (RawTopOriginalJointTangent432 N M) ℝ)-Q0).PosSemidef:=
    rawTopNativeRectCapSpectralUpper432 a0 σ hσ.le Q0 U hQ.isHermitian
      (rawTopNativeRectCapMono432 a0 a0 σ Q0 C U hC (by unfold U;linarith))
  have hW:1≤W:=by unfold W;linarith [div_nonneg hC.1 hU.le]
  have hq:0<q:=by unfold q;exact div_pos (by linarith) hU
  have hq1:q<1:= (div_lt_iff₀ hU).2 (by linarith)
  have hγ:0<γ:=actualSplitRatePositive σ W q hσ hW hq hq1
  have hrow:∀i,∑j,weightAbs (fun i j=>dist (a0 i) (a0 j)) σ Q0 i j≤C:=by
    simpa only [weightAbs,rawTopNativeRectWeight432,mul_comm] using hC.2.1
  have hInv(i j:RawTopOriginalJointTangent432 N M):|(Q0⁻¹) i j|≤Cinv*Real.exp (-γ*dist (a0 i) (a0 j)):=by
    have hh:=actualResolventUniformExp Q0 m U 0 hm hmU (by norm_num) hLower hHi
      (fun i j=>dist (a0 i) (a0 j)) σ C hσ hC.1 (fun _=>dist_self _) (fun _ _=>dist_nonneg) (fun _ _ _=>dist_triangle _ _ _) hrow i j
    simpa only [zero_smul,add_zero] using hh
  have hCinv:0≤Cinv:=by
    let i:RawTopOriginalJointTangent432 N M:=Classical.choice inferInstance
    simpa only [dist_self,mul_zero,Real.exp_zero,mul_one] using (abs_nonneg ((Q0⁻¹) i i)).trans (hInv i i)
  exact ⟨hγ,hCinv,hInv⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualQ0UniformResolvent432
