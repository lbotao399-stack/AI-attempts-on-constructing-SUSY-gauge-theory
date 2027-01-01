import Step05ActualNativeCompletedQ0Positive432
import Step05ActualNativeP2StationarityReceiver432
import Step05ActualNativeStationaryAugmentedReceiver432
import Step05ActualNativeJointKernelGauge432
import Step05ActualNativeL0GaugeCompletionCore432
import Step05ActualNativeX0RtotGaugeIdentity432
import Step05ActualNativeA0AdmittedPhysicalStationaryPair432
import Step05ActualNativeFinePairRealRebind432
import Step05ActualNativeOriginalEmitterUnified432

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


theorem rawTopNativeA0AdmittedActualNormal432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (hParent:∀x:Site N.val,∃!i:I,(G).site (rawTopOriginalJointParent432 N M step x) i=x)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκhist:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hOdd':step.L%2=1)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (B:RawTopPhysicalPotential432 M.val):
    let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
    let Q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
    let D:=rawTopNativeBondReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    let β:=fun ec:Link M.val×Fin 3=>B ec.1 ec.2
    Q*ᵥv=step.κ • (Dᵀ*ᵥβ):=by
  intro v Q D β
  apply rawTopNativeActualNormalFromDirectPair432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap hMember hParent B v
  intro w
  let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
  let A0:=rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step (fun e c=>(B e c:ℂ))
  have hv: (fun e c=>(rawTopOriginalJointFine432 N M v e c:ℂ))=A0:=by
    funext e c
    exact rawTopNativeComplexA0RealRead432 steps step B e c
  have hframe:(fun y c=>(v (.inr (y,c)):ℂ))=fun _ _=>0:=rfl
  have hstat:=rawTopNativeA0AdmittedPhysicalStationaryPair432 J steps hA hJ κmin hmin hκmin row hRow step hNM hOdd'
    hL hOdd hκhist hL' hK hJK hKJ hκs cut center (fun e c=>(B e c:ℂ))
    (fun e c=>(rawTopOriginalJointFine432 N M w e c:ℂ)) (fun y c=>(w (.inr (y,c)):ℂ))
  have hcast:(↑(rawTopNativeActualFinePair432 (step:=step) steps row cut w v+step.κ*∑e:Link M.val×Fin 3,
        rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 w*
        (rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e.1 e.2 v-B e.1 e.2)):ℂ)=0:=by
    push_cast
    rw [rawTopNativeActualFinePairRealRebind432 step steps row cut w v hcd.le hcap,hv]
    simp_rw [rawTopNativeJointBondComplexRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
      ψ hψ0 hψ he hδ hsmall hQpos hMember]
    change _=_
    rw [hframe]
    have hv':(fun e c=>(v (.inl (e,c)):ℂ))=A0:=hv
    rw [hv']
    simp only [Fintype.sum_prod_type (α₁:=Link M.val) (α₂:=Fin 3),
      Fintype.sum_prod_type (α₁:=Site M.val) (α₂:=Fin 4)]
    have hstar(e:Link M.val)(c:Fin 3):star (rawTopNativeJointComplexBond432 (hNM:=hNM) step
      (fun e c=>(rawTopOriginalJointFine432 N M w e c:ℂ)) (fun y c=>(w (.inr (y,c)):ℂ)) e c)=
      rawTopNativeJointComplexBond432 (hNM:=hNM) step
        (fun e c=>(rawTopOriginalJointFine432 N M w e c:ℂ)) (fun y c=>(w (.inr (y,c)):ℂ)) e c:=by
      change star (rawTopNativeJointComplexBond432 (hNM:=hNM) step
        (fun e c=>(w (.inl (e,c)):ℂ)) (fun y c=>(w (.inr (y,c)):ℂ)) e c)=_
      rw [←rawTopNativeJointBondComplexRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        ψ hψ0 hψ he hδ hsmall hQpos hMember]
      simp only [Complex.star_def,Complex.conj_ofReal]
      exact rawTopNativeJointBondComplexRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
        ψ hψ0 hψ he hδ hsmall hQpos hMember w e c
    simp_rw [hstar] at hstat
    simp only [Fintype.sum_prod_type (α₁:=Fin 4) (α₂:=Fin 3)] at hstat
    exact hstat
  exact_mod_cast hcast

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedActualNormal432
