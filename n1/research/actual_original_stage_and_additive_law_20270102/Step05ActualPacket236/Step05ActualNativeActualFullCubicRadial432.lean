import Step05ActualNativeJointFineNoiseQuartic432
import Step05ActualNativeJointFineNoiseRegression432
import Step05ActualNativePriorC4LowerZero432
import Step05ActualNativeSignedPriorDerivativeRadial432

/-! Actual radial regression on every finite physical direction: choose its own
genuine positive radius, without any bound callback, and identify the
multivariate Taylor tensors with original P2 and fine/noise P3. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open scoped Matrix BigOperators ContDiff Topology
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


open scoped NNReal ENNReal Matrix.Norms.L2Operator
local notation "X" => RawTopActualJointAllInput432 N M

theorem rawTopNativeActualFullCubicRadial432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u)
    (v:Y)(B:RawTopPhysicalPotential432 M.val):
    let fine:=rawTopOriginalJointFine432 N M v
    let p:=rawTopNativeJointStrike432 (N:=N) (M:=M) fine (rawTopOriginalJointFrame432 N M v) B
    let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let f:=fun s:ℝ=>F (s•p)
    let g:=rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N old3) cut 0 fine
    let h:=rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N old4) cut 0 fine
    ContDiffAt ℝ 3 (f+g+h) 0∧rawTopNormalizedTaylor432 (f+g+h) 3=
      rawTopOriginalNativeJointP3_432 N M G rad a b hδQ steps step row cut old3 v B:=by
  intro fine p F f g h
  have hF:ContDiffAt ℝ 3 F 0:=rawTopNativeJointFineNoiseActionSmooth432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    rad a b hδQ ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut
  have hf:ContDiffAt ℝ 3 f 0:=by
    have hlin:ContDiffAt ℝ 3 (fun s:ℝ=>s•p) 0:=by fun_prop
    have hF':ContDiffAt ℝ 3 F ((0:ℝ)•p):=by simpa using hF
    exact hF'.comp 0 hlin
  let B0:ℝ:=1+∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖
  have hB0:0<B0:=by
    unfold B0
    have hh:0≤∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖:=Finset.sum_nonneg (fun _ _=>by positivity)
    linarith
  have hBound(e:Link N.val):‖rawTopPhysicalStoredMatrix432 fine e‖≤B0:=by
    have hh:‖rawTopPhysicalStoredMatrix432 fine e‖≤∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖:=
      Finset.single_le_sum (fun _ _=>norm_nonneg _) (Finset.mem_univ e)
    unfold B0
    linarith
  let rr:NNReal:=Real.toNNReal (u/(8*B0))
  have hrval:(rr:ℝ)=u/(8*B0):=Real.coe_toNNReal _ (by positivity)
  have hr:0<rr:=by exact_mod_cast (show (0:ℝ)<(rr:ℝ) by rw [hrval];positivity)
  have hwidth:2*(rr:ℝ)*B0≤u:=by rw [hrval];field_simp; nlinarith
  let A':=fun c:RawTopOrdinarySignedChannel432=>rawTopOrdinarySignedPotential432 N cut 0 c fine
  have hA'(c:RawTopOrdinarySignedChannel432):∀e,‖rawTopPhysicalStoredMatrix432 (A' c) e‖≤B0:=
    rawTopOriginalSignedStoredBound432 N fine B0 hBound cut 0 c
  have hg:ContDiffAt ℝ 3 g 0:=by
    unfold g rawTopActualSignedPriorValue432
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro c _
    exact (rawTopActualC3PriorAnalytic432 N old3 (A' c) B0 u rr hB0.le hr hwidth (hA' c) hOld3).contDiffAt
  have hh:ContDiffAt ℝ 3 h 0:=by
    unfold h rawTopActualSignedPriorValue432
    apply ContDiffAt.div_const
    apply ContDiffAt.sum
    intro c _
    exact (rawTopActualC4PriorAnalytic432 N old4 (A' c) B0 u rr hB0.le hr hwidth (hA' c) hOld4).contDiffAt
  refine ⟨(hf.add hg).add hh,?_⟩
  have hAdd1:rawTopNormalizedTaylor432 (f+g+h) 3=
      rawTopNormalizedTaylor432 (f+g) 3+rawTopNormalizedTaylor432 h 3:=by
    exact rawTopNormalizedTaylorAdd432 (f+g) h 3 (hf.add hg) hh
  have hAdd2:rawTopNormalizedTaylor432 (f+g) 3=
      rawTopNormalizedTaylor432 f 3+rawTopNormalizedTaylor432 g 3:=
    rawTopNormalizedTaylorAdd432 f g 3 hf hg
  rw [hAdd1,hAdd2,
    rawTopActualSignedC3PriorLeading432 N old3 fine cut 0 B0 u rr hB0.le hr hwidth hBound hOld3,
    rawTopNativeActualSignedC4PriorThreeZero432 N old4 fine cut 0 B0 u rr hB0.le hr hwidth hBound hOld4]
  have hf3:=(rawTopNativeJointFineNoiseQuadraticCubic432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut fine (rawTopOriginalJointFrame432 N M v) B).2
  unfold f
  rw [rawTopNormalizedTaylorEq432,rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F p 3 hF]
  change iteratedFDeriv ℝ 3 F 0 (fun _=>p)/(Nat.factorial 3:ℝ)=_ at hf3
  rw [hf3,add_zero]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualFullCubicRadial432
