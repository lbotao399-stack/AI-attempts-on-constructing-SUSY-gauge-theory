import Step05ActualNativeA0AdmittedPhysicalStationaryValue432
import Step05ActualNativeDirectFineP2ComplexSelf432
import Step05ActualNativeJointNoiseFullQuadratic432
import Step05ActualNativeJointBondComplexRead432

/-! Rebind the true modal Schur stationary value to the same original
real joint P2 with actual compact centered bond Taylor coefficient
and actual appended outgoing signed F/E row. -/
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


theorem rawTopNativeA0AdmittedActualP2Value432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκhist:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hOdd':step.L%2=1)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (J':ℕ)(hA':ActualHistUniformAdmission432 J' (steps++[step]))(hJ':1≤J')
    (hκ':∀s∈steps++[step],κmin≤s.κ)(hRow':ActualOldHistUniformRowChoice432 J' κmin (rawTopOriginalOutputRow432 row))
    (hcd':0≤(rawTopOriginalOutputRow432 row).cdfine)
    (hcap':∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 (steps++[step]) (rawTopOriginalOutputRow432 row) z i j|))
    (cutC:RawTopOrdinaryCoordinate432 M)(B:RawTopPhysicalPotential432 M.val):
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    rawTopOriginalNativeJointP2_432 N M G rad a b hδQ steps step row cut v B=
      rawTopOrdinaryFineP2_432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B:=by
  intro v
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A0:=rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step (fun e c=>(B e c:ℂ))
  have hv:(fun e c=>(rawTopOriginalJointFine432 N M v e c:ℂ))=A0:=by
    funext e c
    exact rawTopNativeComplexA0RealRead432 steps step B e c
  have hframe:(fun y c=>(v (.inr (y,c)):ℂ))=fun _ _=>0:=rfl
  have hstat:=rawTopNativeA0AdmittedPhysicalStationaryValue432 J J' steps hA hJ κmin hmin hκmin row hRow step hNM hOdd'
    hL hOdd hκhist hL' hK hJK hKJ hκs hA' hJ' hκ' hRow' cut center cutC (fun e c=>(B e c:ℂ))
  let d:=fun e c=>rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c v
  have hd(e:Link M.val)(c:Fin 3):(d e c:ℂ)=rawTopNativeJointComplexBond432 (hNM:=hNM) step A0 (fun _ _=>0) e c:=by
    unfold d
    rw [rawTopNativeJointBondComplexRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos hMember,hframe]
    have hv':(fun e c=>(v (.inl (e,c)):ℂ))=A0:=hv
    rw [hv']
  have hnoise:=rawTopNativeJointNoiseFullQuadratic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn step.κ rad
    ψ hψ0 hψ he hδ hsmall hQpos a b hδQ v B
  simp_rw [rawTopNativeJointBondLinearRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ (he.mono fun a ha y=>(ha y).1) hδ hsmall hQpos] at hnoise
  change _=(step.κ/2)*∑e:Link M.val,∑c:Fin 3,(B e c-d e c)^2 at hnoise
  unfold rawTopOriginalNativeJointP2_432
  change rawTopOrdinaryFineP2_432 N steps row cut center (rawTopOriginalJointFine432 N M v)+_=_
  rw [hnoise]
  apply Complex.ofReal_injective
  apply (mul_left_cancel₀ (by norm_num:(2:ℂ)≠0))
  push_cast
  rw [mul_add,rawTopNativeDirectFineP2ComplexSelf432 N steps row cut center _ hcd.le hcap,
    rawTopNativeDirectFineP2ComplexSelf432 M (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0 B hcd' hcap',hv]
  have he(e:Link M.val)(c:Fin 3):star ((d e c:ℂ)-(B e c:ℂ))*((d e c:ℂ)-(B e c:ℂ))=
      ((B e c:ℂ)-(d e c:ℂ))^2:=by
    rw [star_sub,Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal]
    ring
  change rawTopNativeFinePairComplex432 steps row cut center A0 A0+
      (step.κ:ℂ)*(∑x:Site M.val,∑k:Fin 4×Fin 3,
        star (rawTopNativeJointComplexBond432 (hNM:=hNM) step A0 (fun _ _=>0) (x,k.1) k.2-(B (x,k.1) k.2:ℂ))*
        (rawTopNativeJointComplexBond432 (hNM:=hNM) step A0 (fun _ _=>0) (x,k.1) k.2-(B (x,k.1) k.2:ℂ)))=
      rawTopNativeFinePairComplex432 (steps++[step]) (rawTopOriginalOutputRow432 row) cutC 0
        (fun e c=>(B e c:ℂ)) (fun e c=>(B e c:ℂ)) at hstat
  simp_rw [←hd,he] at hstat
  rw [show (2:ℂ)*((step.κ:ℂ)/2*(∑e:Link M.val,∑c:Fin 3,((B e c:ℂ)-(d e c:ℂ))^2))=
    (step.κ:ℂ)*(∑e:Link M.val,∑c:Fin 3,((B e c:ℂ)-(d e c:ℂ))^2) by ring]
  simpa only [Fintype.sum_prod_type (α₁:=Fin 4) (α₂:=Fin 3),Fintype.sum_prod_type (α₁:=Site M.val) (α₂:=Fin 4)] using hstat
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedActualP2Value432
