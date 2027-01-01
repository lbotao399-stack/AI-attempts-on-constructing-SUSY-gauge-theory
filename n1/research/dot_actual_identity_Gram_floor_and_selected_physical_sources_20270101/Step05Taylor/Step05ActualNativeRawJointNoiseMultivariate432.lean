import Step05ActualNativeRawJointNoiseWithCenter432
import Step05ActualNativeRawPredictorFlatValue432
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

abbrev RawTopActualJointAllInput432(N M:ℕ+):Type:=
  ActualFrameInput N.val×((Site M.val×Fin 3→ℝ)×ActualFrameInput M.val)
local notation "X" => RawTopActualJointAllInput432 N M

def rawTopNativeJointNoiseField432 (κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (p:X):ℝ:=
  let Uf:=V p.1
  let Φ:=fun y=>actualFrameExpGroup (fun c=>p.2.1 (y,c))
  let Uc:=fun e=>actualFrameExpGroup (fun c=>p.2.2 (e,c))
  (κ/2)*∑ e:Link M.val,(2-traceReal (fundamental (Uc e*(rawTopOriginalJointBond432 G rad Uf a b hδQ Φ e)⁻¹)))

def rawTopNativeJointStrike432(fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)
    (coarse:RawTopPhysicalPotential432 M.val):X:=
  (fun p=>fine p.1 p.2,(fun p=>χ p.1 p.2,fun p=>coarse p.1 p.2))

theorem rawTopNativeJointNoiseFieldRadial432(κ rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)(s:ℝ):
    rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ
      (s • rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse)=
    rawTopOriginalJointNoiseScalar432 G κ rad a b hδQ fine χ coarse s:=by
  unfold rawTopNativeJointNoiseField432 rawTopNativeJointStrike432 rawTopOriginalJointNoiseScalar432
  simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  have hU:V (s • (fun p:Link N.val×Fin 3=>fine p.1 p.2))=rawTopOriginalPotentialGroup432 fine s:=by
    funext e
    simp [actualOldPhysicalInsertedField432,rawTopOriginalPotentialGroup432,smul_eq_mul]
  rw [hU]
  rfl

theorem actualOldNativeRawJointNoiseMultivariateSmooth432 (κ:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1)
    (rad:ℝ)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)):
    ContDiffAt ℝ ⊤ (rawTopNativeJointNoiseField432 (hNM:=hNM) T axialDecode member decode δF δQ Cn κ rad a b hδQ) 0:=by
  let Uf:=fun p:X=>V p.1
  let Φ:=fun p:X=>fun y=>actualFrameExpGroup (fun c=>p.2.1 (y,c))
  let Uc:=fun p:X=>fun e=>actualFrameExpGroup (fun c=>p.2.2 (e,c))
  let c:=fun p:X=>fun y=>rawTopOriginalCenter432 G rad (Uf p) y
  let Q:=fun p:X=>fun e=>rawPredictor432 G (Uf p) a b hδQ e
  have hv:ContDiffAt ℝ ⊤ (Prod.fst:X→A) 0:=contDiffAt_fst
  have hvt:Tendsto (Prod.fst:X→A) (𝓝 0) (𝓝 0):=hv.continuousAt.tendsto
  have hΦ:∀y i j,ContDiffAt ℝ ⊤ (fun p:X=>fundamental (Φ p y) i j) 0:=by
    intro y i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hUc:∀e i j,ContDiffAt ℝ ⊤ (fun p:X=>fundamental (Uc p e) i j) 0:=by
    intro e i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hc:∀y i j,ContDiffAt ℝ ⊤ (fun p:X=>fundamental (c p y) i j) 0:=by
    intro y i j
    have hcv:ContDiffAt ℝ ⊤ (fun p:X=>fundamental (actualFrameExpGroup (ψ y p.1)) i j) 0:=
      rawTopGroupExpEntrySmoothAt432 0 _ ((hψ y).comp 0 hv) i j
    apply hcv.congr_of_eventuallyEq
    filter_upwards [hvt.eventually he] with p hp
    simp [c,Uf,hp y]
  have hQ:∀e i j,ContDiffAt ℝ ⊤ (fun p:X=>fundamental (Q p e) i j) 0:=by
    intro e i j
    change ContDiffAt ℝ ⊤ ((fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e) i j) ∘ Prod.fst) 0
    exact (actualOldNativeRawPredictorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b
       hδ hsmall hQpos hδQ i j).comp 0 hv
  have hJ:∀e i j,ContDiffAt ℝ ⊤ (fun p:X=>fundamental (rawTopOriginalJointBond432 G rad (Uf p) a b hδQ (Φ p) e) i j) 0:=by
    intro e i j
    change ContDiffAt ℝ ⊤ (fun p:X=>fundamental (Φ p e.1*(c p e.1*Q p e*(c p (advance e.1 e.2))⁻¹)*(Φ p (advance e.1 e.2))⁻¹) i j) 0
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
  unfold rawTopNativeJointNoiseField432
  change ContDiffAt ℝ ⊤ (fun p:X=>(κ/2)*(∑ e:Link M.val,(2-traceReal
    (fundamental (Uc p e*(rawTopOriginalJointBond432 G rad (Uf p) a b hδQ (Φ p) e)⁻¹))))) 0
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro e _
  apply ContDiffAt.sub contDiffAt_const
  unfold traceReal Matrix.trace
  have hh:ContDiffAt ℝ ⊤ (fun p:X=>∑ i:Fin 2,(fundamental (Uc p e*(rawTopOriginalJointBond432 G rad (Uf p) a b hδQ (Φ p) e)⁻¹)) i i) 0:=by
    apply ContDiffAt.sum
    intro i _
    exact rawTopGroupProductEntrySmoothAt432 0 _ _ (hUc e)
      (rawTopGroupInverseEntrySmoothAt432 0 _ (hJ e)) i i
  exact Complex.reCLM.contDiff.contDiffAt.comp _ hh

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointNoiseFieldRadial432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawJointNoiseMultivariateSmooth432
