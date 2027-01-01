import Step05ActualNativeGaugePredictorDerivative432
import Step05ActualNativeQuaternionInvDerivative432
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

def rawTopNativeJointBondField432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (p:Y)(e:Link M.val):SU2:=
  rawTopOriginalJointBond432 G rad (V (fun x=>p (.inl x))) a b hδQ
    (fun y=>actualFrameExpGroup (fun c=>p (.inr (y,c)))) e

theorem rawTopNativeJointBondFieldRadial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (p:Y)(e:Link M.val)(s:ℝ):
    rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ (s • p) e=
      rawTopOriginalJointBond432 G rad (rawTopOriginalPotentialGroup432 (rawTopOriginalJointFine432 N M p) s)
        a b hδQ (rawTopOriginalFrameGroup432 (rawTopOriginalJointFrame432 N M p) s) e:=by
  unfold rawTopNativeJointBondField432
  have hU:V (fun x=>(s • p) (.inl x))=rawTopOriginalPotentialGroup432 (rawTopOriginalJointFine432 N M p) s:=by
    funext e
    simp [actualOldPhysicalInsertedField432,rawTopOriginalPotentialGroup432,rawTopOriginalJointFine432,smul_eq_mul]
  rw [hU]
  rfl

theorem rawTopNativeJointBondFieldSmooth432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (e:Link M.val)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (rawTopNativeJointBondField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ p e) i j) 0:=by
  let v:=fun p:Y=>fun x:Link N.val×Fin 3=>p (.inl x)
  have hv:ContDiffAt ℝ ⊤ v 0:=by apply contDiffAt_pi';intro x;fun_prop
  have hv0:v 0=0:=rfl
  have hvt:Tendsto v (𝓝 (0:Y)) (𝓝 (0:A)):=by simpa [hv0] using hv.continuousAt.tendsto
  let Uf:=fun p:Y=>V (v p)
  let Φ:=fun p:Y=>fun y=>actualFrameExpGroup (fun c=>p (.inr (y,c)))
  let c:=fun p:Y=>fun y=>rawTopOriginalCenter432 G rad (Uf p) y
  let Q:=fun p:Y=>fun e=>rawPredictor432 G (Uf p) a b hδQ e
  have hΦ:∀y i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (Φ p y) i j) 0:=by
    intro y i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hc:∀y i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (c p y) i j) 0:=by
    intro y i j
    have hcv:ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (actualFrameExpGroup (ψ y (v p))) i j) 0:=
      rawTopGroupExpEntrySmoothAt432 0 _ ((hψ y).comp 0 hv) i j
    apply hcv.congr_of_eventuallyEq
    filter_upwards [hvt.eventually he] with p hp
    simp [c,Uf,hp y]
  have hQ:∀e i j,ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (Q p e) i j) 0:=by
    intro e i j
    change ContDiffAt ℝ ⊤ ((fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e) i j) ∘ v) 0
    exact (actualOldNativeRawPredictorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b
       hδ hsmall hQpos hδQ i j).comp 0 hv
  change ContDiffAt ℝ ⊤ (fun p:Y=>fundamental (Φ p e.1*(c p e.1*Q p e*(c p (advance e.1 e.2))⁻¹)*(Φ p (advance e.1 e.2))⁻¹) i j) 0
  apply rawTopGroupProductEntrySmoothAt432
  · intro i j
    apply rawTopGroupProductEntrySmoothAt432
    · exact hΦ e.1
    · intro i j
      apply rawTopGroupProductEntrySmoothAt432
      · intro i j
        exact rawTopGroupProductEntrySmoothAt432 0 _ _ (hc e.1) (hQ e) i j
      · exact rawTopGroupInverseEntrySmoothAt432 0 _ (hc (advance e.1 e.2))
  · exact rawTopGroupInverseEntrySmoothAt432 0 _ (hΦ (advance e.1 e.2))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondFieldRadial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointBondFieldSmooth432
