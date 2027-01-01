import Step05ActualNativeWeightedSubreadEnergy432
import Step05ActualNativePhysicalReadEnergy432
import Step05ActualNativeJointP2FullPhysical432
import Step05ActualNativeClosedCochain432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter XuGap.ActualNativeAdditiveAxialCurl851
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


theorem rawTopNativePhysicalRowsEnergy432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(p:Y):
    let Cfine:=∑x:Site N.val,∑c:Fin 3,∑i:Fin 4,∑j:Fin 4,(XuGap.ActualNativeAdditiveAxialCurl851.curl
      (fun e=>rawTopOriginalJointFine432 N M p e c) x i j)^2
    let Nnoise:=∑e:Link M.val,∑c:Fin 3,(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2
    let η:=min (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
    η*(Cfine+Nnoise)≤p⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥp):=by
  classical
  intro Cfine Nnoise η
  let C:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
  have hH:0<(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by positivity
  let f:=fun e:RawTopNativeFineFaceColor432 N=>rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) e 1
  let F:=∑e:RawTopNativeFineFaceColor432 N,(f e)^2
  have hf:Cfine≤16*F:=by
    have hh:∀x:Site N.val,∀c:Fin 3,
      ∑i:Fin 4,∑j:Fin 4,(curl (fun e=>rawTopOriginalJointFine432 N M p e c) x i j)^2≤16*∑d:HistTwo,(f (x,d,c))^2:=
      fun x c=>rawTopNativeCurlAllEnergy432 p x c
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun (x:Site N.val) _=>Finset.sum_le_sum (s:=Finset.univ) (fun (c:Fin 3) _=>hh x c))
    have hF:∑x:Site N.val,∑c:Fin 3,16*∑d:HistTwo,(f (x,d,c))^2=16*F:=by
      simp_rw [←Finset.mul_sum]
      congr 1
      unfold F
      rw [Fintype.sum_prod_type (fun e:Site N.val×HistTwo×Fin 3=>(f e)^2)]
      apply Finset.sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type (fun e:HistTwo×Fin 3=>(f (x,e.1,e.2))^2)]
      exact Finset.sum_comm
    exact h.trans_eq hF
  have hC:p⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥp)=∑k:RawTopNativeJointRow432 N M,(C*ᵥp) k^2:=by
    rw [rawTopNativeJointqGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd.le hκ.le hcap]
    change p⬝ᵥ((Cᵀ*C)*ᵥp)=_
    rw [rawTopFiniteQuadraticEnergy432]
    unfold rawTopFiniteQuadratic432
    ring
  have hs:row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*F+step.κ*Nnoise≤
      ∑k:RawTopNativeJointRow432 N M,(C*ᵥp) k^2:=by
    let inj:=fun e:RawTopNativeFineFaceColor432 N=>(rawTopNativeIdentityChannel432,e,false)
    let nf:=fun e:Link M.val×Fin 3=>rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 p
    have hInj:Function.Injective inj:=fun a b h=>congrArg (fun t=>t.2.1) h
    have hread:∀e:RawTopNativeFineFaceColor432 N,(C*ᵥp) (.inl (inj e))=
        Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*f e:=by
      intro e
      unfold C
      rw [rawTopNativeP2ReadMatrixAction432]
      change Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
        rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOrdinarySignedPotential432 N cut _ rawTopNativeIdentityChannel432
        (rawTopOriginalJointFine432 N M p)) e 1=_
      rw [rawTopNativeIdentitySignedPotential432]
    have hn:∀e:Link M.val×Fin 3,(C*ᵥp) (.inr e)=Real.sqrt step.κ*nf e:=by
      intro e
      unfold C
      rw [rawTopNativeP2ReadMatrixAction432]
      rfl
    have hh:=rawTopNativeWeightedSubreadEnergy432 f nf (C*ᵥp) inj id hInj Function.injective_id
      (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ)) step.κ
      (div_nonneg hcd.le hH.le) hκ.le hread hn
    have hnf:∑e:Link M.val×Fin 3,(nf e)^2=Nnoise:=Fintype.sum_prod_type _
    rw [hnf] at hh
    exact hh
  have hη:0≤η:=by unfold η;positivity
  have hηf:η*16≤row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by
    have h:=min_le_left (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
    change η≤_ at h
    field_simp at h ⊢
    nlinarith
  have hηn:η≤step.κ:=min_le_right _ _
  have hF:0≤F:=by unfold F;positivity
  have hN:0≤Nnoise:=by unfold Nnoise;positivity
  rw [hC]
  refine le_trans ?_ hs
  rw [mul_add]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hf hη).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hηf hF)
  · exact mul_le_mul_of_nonneg_right hηn hN

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalRowsEnergy432
