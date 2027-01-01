import Step05ActualNativeRawPredictorFlatSmooth432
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

theorem rawTopGroupProductEntrySmoothAt432 {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (x:X)(f g:X→SU2)
    (hf:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (f t) i j) x)
    (hg:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (g t) i j) x)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun t=>fundamental (f t*g t) i j) x:=by
  simp only [fund_mul,Matrix.mul_apply]
  exact ContDiffAt.sum (fun k _=>(hf i k).mul (hg k j))

theorem rawTopGroupInverseEntrySmoothAt432 {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (x:X)(f:X→SU2)
    (hf:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (f t) i j) x)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun t=>fundamental (f t)⁻¹ i j) x:=by
  simp only [fund_inv,Matrix.star_apply]
  exact Complex.conjCLE.contDiff.contDiffAt.comp _ (hf j i)

theorem rawTopGroupExpEntrySmoothAt432 {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
    (x:X)(v:X→(Fin 3→ℝ))(hv:ContDiffAt ℝ ⊤ v x)(i j:Fin 2):
    ContDiffAt ℝ ⊤ (fun t=>fundamental (actualFrameExpGroup (v t)) i j) x:=by
  simp only [actualFrameExpGroupMatrix]
  exact (actualFrameExpEntrySmooth432 i j).contDiffAt.comp x hv

theorem actualOldNativeRawJointNoiseFlatSmooth432 (κ:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)(hδQ:(G).δQ≤1):
    ∃rad:ℝ,0<rad∧∀(fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)
      (coarse:RawTopPhysicalPotential432 M.val),
      ContDiffAt ℝ ⊤ (rawTopOriginalJointNoiseScalar432 G κ rad a b hδQ fine χ coarse) 0:=by
  obtain ⟨rad,hr,ψ,hψ0,hψ,he⟩:=actualOldNativeRawCenterFlatAllSites432 (hNM:=hNM) T axialDecode member decode δF δQ Cn hδ hsmall
  refine ⟨rad,hr,?_⟩
  intro fine χ coarse
  let v:=fun s:ℝ=>fun p:Link N.val×Fin 3=>s*fine p.1 p.2
  have hv:ContDiffAt ℝ ⊤ v 0:=by apply contDiffAt_pi';intro p;fun_prop
  have hv0:v 0=0:=by ext p;simp [v]
  have hvt:Tendsto v (𝓝 (0:ℝ)) (𝓝 (0:A)):=by simpa [hv0] using hv.continuousAt.tendsto
  let Uf:=rawTopOriginalPotentialGroup432 fine
  have hUf:∀s,Uf s=V (v s):=by
    intro s;funext e
    simp [Uf,rawTopOriginalPotentialGroup432,v,actualOldPhysicalInsertedField432]
  let Φ:=rawTopOriginalFrameGroup432 χ
  let Uc:=rawTopOriginalPotentialGroup432 coarse
  let c:=fun s:ℝ=>fun y=>rawTopOriginalCenter432 G rad (Uf s) y
  let Q:=fun s:ℝ=>fun e=>rawPredictor432 G (Uf s) a b hδQ e
  have hΦ:∀y i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Φ s y) i j) 0:=by
    intro y i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hUc:∀e i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Uc s e) i j) 0:=by
    intro e i j
    apply rawTopGroupExpEntrySmoothAt432
    apply contDiffAt_pi'
    intro d
    fun_prop
  have hc:∀y i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (c s y) i j) 0:=by
    intro y i j
    have hh:ContDiffAt ℝ ⊤ (ψ y) (v 0):=by simpa [hv0] using hψ y
    have hcv:ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (actualFrameExpGroup (ψ y (v s))) i j) 0:=
      rawTopGroupExpEntrySmoothAt432 0 _ (hh.comp 0 hv) i j
    apply hcv.congr_of_eventuallyEq
    filter_upwards [hvt.eventually he] with s hs
    simp [c,hUf,hs y]
  have hQ:∀e i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Q s e) i j) 0:=by
    intro e i j
    simp only [Q,hUf]
    change ContDiffAt ℝ ⊤ ((fun t:A=>fundamental (rawPredictor432 G (V t) a b hδQ e) i j) ∘ v) 0
    have hh:=actualOldNativeRawPredictorFlatSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a e b
       hδ hsmall hQpos hδQ i j
    rw [←hv0] at hh
    exact hh.comp 0 hv
  have hJ:∀e i j,ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (rawTopOriginalJointBond432 G rad (Uf s) a b hδQ (Φ s) e) i j) 0:=by
    intro e i j
    change ContDiffAt ℝ ⊤ (fun s:ℝ=>fundamental (Φ s e.1*(c s e.1*Q s e*(c s (advance e.1 e.2))⁻¹)*(Φ s (advance e.1 e.2))⁻¹) i j) 0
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
  unfold rawTopOriginalJointNoiseScalar432
  change ContDiffAt ℝ ⊤ (fun s:ℝ=>(κ/2)*(∑ e:Link M.val,(2-traceReal
    (fundamental (Uc s e*(rawTopOriginalJointBond432 G rad (Uf s) a b hδQ (Φ s) e)⁻¹))))) 0
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro e _
  apply ContDiffAt.sub contDiffAt_const
  unfold traceReal Matrix.trace
  have hh:ContDiffAt ℝ ⊤ (fun s:ℝ=>∑ i:Fin 2,(fundamental (Uc s e*(rawTopOriginalJointBond432 G rad (Uf s) a b hδQ (Φ s) e)⁻¹)) i i) 0:=by
    apply ContDiffAt.sum
    intro i _
    exact rawTopGroupProductEntrySmoothAt432 0 _ _ (hUc e)
      (rawTopGroupInverseEntrySmoothAt432 0 _ (hJ e)) i i
  exact Complex.reCLM.contDiff.contDiffAt.comp _ hh

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopGroupProductEntrySmoothAt432
#print axioms Step17Source.Occupied.Marked.rawTopGroupInverseEntrySmoothAt432
#print axioms Step17Source.Occupied.Marked.rawTopGroupExpEntrySmoothAt432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawJointNoiseFlatSmooth432
