import Step05ActualNativeJointGaugeOrbitPacking432
import Step05ActualNativeActualFullQuarticRadial432
import Step05ActualNativePriorMultivarSignedFour432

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

def rawTopNativeFullJointActionFour432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(p:X):ℝ:=
  rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut p+
  rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N old3) cut 0 (rawTopNativeJointFineExtractCLM432 p) 1+
  rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N old4) cut 0 (rawTopNativeJointFineExtractCLM432 p) 1

theorem rawTopNativeFullJointActionQuartic432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hOld3:rawTopActualC3PriorWeighted432 old3 u)(hOld4:rawTopActualC4PriorWeighted432 old4 u):
    let F:=rawTopNativeFullJointActionFour432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut old3 old4
    ContDiffAt ℝ 4 F 0∧∀(v:Y)(B:RawTopPhysicalPotential432 M.val),
      iteratedFDeriv ℝ 4 F 0 (fun _=>rawTopNativePackJoint432 (N:=N) (M:=M) v B)/(Nat.factorial 4:ℝ)=
        rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B:=by
  intro F
  let L:=rawTopNativeJointFineExtractCLM432 (N:=N) (M:=M)
  have hF:ContDiffAt ℝ 4 F 0:=by
    unfold F rawTopNativeFullJointActionFour432
    apply ContDiffAt.add
    · apply ContDiffAt.add
      · exact rawTopNativeJointFineNoiseActionSmoothFour432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
          rad a b hδQ ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut
      · have hh:ContDiffAt ℝ 4 (fun u0:RawTopPhysicalPotential432 N.val=>rawTopActualSignedPriorValue432 N
            (rawTopActualC3PriorValue432 N old3) cut 0 u0 1) (L 0):=by
          simpa using rawTopNativeActualSignedC3PriorMultivarFour432 N old3 cut 0 u hu hOld3
        exact hh.comp 0 L.contDiff.contDiffAt
    · have hh:ContDiffAt ℝ 4 (fun u0:RawTopPhysicalPotential432 N.val=>rawTopActualSignedPriorValue432 N
          (rawTopActualC4PriorValue432 N old4) cut 0 u0 1) (L 0):=by
        simpa using rawTopNativeActualSignedC4PriorMultivarFour432 N old4 cut 0 u hu hOld4
      exact hh.comp 0 L.contDiff.contDiffAt
  refine ⟨hF,?_⟩
  intro v B
  let p:=rawTopNativePackJoint432 (N:=N) (M:=M) v B
  let fine:=rawTopOriginalJointFine432 N M v
  have hp:L p=fine:=rfl
  rw [←rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F p 4 hF,←rawTopNormalizedTaylorEq432]
  have hEq:(fun s:ℝ=>F (s•p))=
      (fun s:ℝ=>rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut (s•p))+
      rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N old3) cut 0 fine+
      rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N old4) cut 0 fine:=by
    funext s
    unfold F rawTopNativeFullJointActionFour432
    change _+rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N old3) cut 0 (L (s•p)) 1+
      rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N old4) cut 0 (L (s•p)) 1=_
    rw [map_smul,hp,rawTopNativeActualSignedC3PriorScale432,rawTopNativeActualSignedC4PriorScale432]
    rfl
  rw [hEq]
  exact (rawTopNativeActualFullQuarticRadial432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ he
    hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut old3 old4 u hu hOld3 hOld4 v B).2

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFullJointActionQuartic432
