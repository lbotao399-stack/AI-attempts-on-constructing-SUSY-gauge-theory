import Step05ActualNativeJointFineNoiseSemantic432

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

theorem rawTopNativeJointFineNoiseQuadraticCubic432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)(cut:RawTopOrdinaryCoordinate432 N)
    (fine:RawTopPhysicalPotential432 N.val)(χ:Site M.val→Fin 3→ℝ)(coarse:RawTopPhysicalPotential432 M.val)
    :let p:=rawTopNativeJointStrike432 (N:=N) (M:=M) fine χ coarse
    let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut
    let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    iteratedFDeriv ℝ 2 F 0 (fun _=>p)/(Nat.factorial 2:ℝ)=
      rawTopOrdinaryFineP2_432 N steps row cut center fine+
      rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ fine χ coarse 2 ∧
    iteratedFDeriv ℝ 3 F 0 (fun _=>p)/(Nat.factorial 3:ℝ)=
      rawTopOrdinaryFineP3_432 N steps row cut center fine+
      rawTopOriginalJointNoiseCoeff432 G step.κ rad a b hδQ fine χ coarse 3:=by
  intro p F center
  let U:=actualOldHistUniformContourWidth432 J κmin row
  have hU:0<U:=(actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0).1
  let B0:ℝ:=1+∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖
  have hB0:0<B0:=by
    unfold B0
    have h:0≤∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖:=Finset.sum_nonneg (fun e _=>by positivity)
    linarith
  have hBound(e:Link N.val):‖rawTopPhysicalStoredMatrix432 fine e‖≤B0:=by
    have h:‖rawTopPhysicalStoredMatrix432 fine e‖≤∑e:Link N.val,‖rawTopPhysicalStoredMatrix432 fine e‖:=
      Finset.single_le_sum (f:=fun i:Link N.val=>‖rawTopPhysicalStoredMatrix432 fine i‖) (fun i _=>by positivity) (Finset.mem_univ e)
    unfold B0
    linarith
  let rr:NNReal:=Real.toNNReal (U/(8*B0))
  have hrval:(rr:ℝ)=U/(8*B0):=Real.coe_toNNReal _ (by positivity)
  have hr:0<rr:=by exact_mod_cast (show (0:ℝ)<(rr:ℝ) by rw [hrval];positivity)
  have hu:2*(rr:ℝ)*B0≤U/4:=by rw [hrval];field_simp; nlinarith
  have h2:=rawTopNativeJointFineNoiseTaylorSplit432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut fine χ coarse 2 (by decide)
  have h3:=rawTopNativeJointFineNoiseTaylorSplit432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ he hδ hsmall hQpos J steps hA hJ κmin hmin hκ row hRow cut fine χ coarse 3 (by decide)
  rw [rawTopNormalizedTaylorEq432,
    rawTopNativeRadialSignedFineQuadratic432 N J steps hA hJ κmin hmin hκ row hRow fine B0 rr hB0.le hr hBound hu cut center] at h2
  rw [rawTopNormalizedTaylorEq432,
    rawTopOriginalPhysicalSignedFineScalarP3_432 N J steps hA hJ κmin hmin hκ row hRow fine B0 rr hB0.le hr hBound hu cut center] at h3
  exact ⟨h2,h3⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointFineNoiseQuadraticCubic432
