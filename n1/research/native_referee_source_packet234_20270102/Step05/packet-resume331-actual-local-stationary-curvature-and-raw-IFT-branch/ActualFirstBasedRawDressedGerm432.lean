import ActualFirstBasedCompactAmbientCost432
import Step05ActualNativeRawRootedLocalModel432
import ActualFirstRawCompactGaugeCore432

/-! Exact same raw selected compact rooted minimizer dressed by the
actual preliminary root-to-member transport. Its selected compact
minimum for the literal based bank is h_raw(i) P_i^-1. This is the
same physical frame, not a new fit; the actual root path is empty.
Local log/mean centering will reenter the true ambient based IFT. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairPathCompatibility851
set_option maxHeartbeats 2000000
open scoped Matrix BigOperators ContDiff Topology
open Filter
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I TagA TagB Box Edge Face:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=I) (Order:=FrameOrder)
 (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
local notation "U0"=>(fun (_:Link n)=>(1:SU2))
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "V"=>Fin 3→ℝ
local notation "S"=>I→V

def actualFirstRawDressedPrelim432(y:Site m)(p:I→List Step)(U:Config n)(i:I):SU2:=
  signedTransport U (G.site y (G.root y)) (p i)

def actualFirstRawDressedBank432(y:Site m)(p:I→List Step)(U:Config n):I→I→FrameOrder→SU2:=
  actualOldPairGauge432 (actualFirstRawDressedPrelim432 G y p U) (rawPair432 G U y)

def actualFirstRawDressedMin432(y:Site m)(p:I→List Step)(U:Config n)(i:I):SU2:=
  rawRootedMin432 G U y i*(actualFirstRawDressedPrelim432 G y p U i)⁻¹

theorem actualFirstRawDressedMinRoot432(y:Site m)(p:I→List Step)(hp:p (G.root y)=[])
    (U:Config n):actualFirstRawDressedMin432 G y p U (G.root y)=1:=by
  simp [actualFirstRawDressedMin432,actualFirstRawDressedPrelim432,hp,rawRootedMinRoot432,signedTransport]

theorem actualFirstRawDressedMinCost432(y:Site m)(p:I→List Step)(U:Config n):
    ∀h:I→SU2,totalCost (actualFirstRawDressedBank432 G y p U)
      (actualOldUniformReference432 FrameOrder) (actualFirstRawDressedMin432 G y p U)≤
    totalCost (actualFirstRawDressedBank432 G y p U) (actualOldUniformReference432 FrameOrder) h:=by
  intro h
  have he:actualOldFrameGauge432 (actualFirstRawDressedPrelim432 G y p U) 1 (rawRootedMin432 G U y)=actualFirstRawDressedMin432 G y p U:=by
    funext i
    simp only [actualOldFrameGauge432,actualFirstRawDressedMin432,one_mul]
  have h0:=actualOldTotalCostGaugeMinimum432
      (actualFirstRawDressedPrelim432 G y p U) 1 (rawPair432 G U y)
      (actualOldUniformReference432 FrameOrder) (rawRootedMin432 G U y)
      (rawRootedMinCost432 G U y) h
  rw [he] at h0
  exact h0

theorem actualFirstRawDressedChordSmall432(y:Site m)(p:I→List Step)(ε:ℝ)(hε:0<ε):
    ∀ᶠ U:Config n in 𝓝 U0,∀i:I,chord (actualFirstRawDressedMin432 G y p U i)<ε:=by
  have hP:∀ᶠ U:Config n in 𝓝 U0,∀i:I,chord (actualFirstRawDressedPrelim432 G y p U i)<ε/2:=by
    simp only [Filter.eventually_all]
    intro i
    exact rawTopNativeRawPathChordSmallIdentity432 _ _ _ (by positivity)
  filter_upwards [rawTopNativeRawRootedChordSmallIdentity432 G y (ε/2) (by positivity),hP] with U hU hP
  intro i
  unfold actualFirstRawDressedMin432
  exact (nativeChordMul _ _).trans_lt (by rw [chordInv];linarith [hU i,hP i])

theorem actualFirstRawDressedLogTendsto432(y:Site m)(p:I→List Step):
    Tendsto (fun U:Config n=>fun i:I=>actualOldCompactLogVector432 (actualFirstRawDressedMin432 G y p U i))
      (𝓝 U0) (𝓝 (0:S)):=by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ:=min 1 (ε/(Real.pi+1))
  have hδ:0<δ:=lt_min (by norm_num) (div_pos hε (by positivity [Real.pi_pos]))
  filter_upwards [actualFirstRawDressedChordSmall432 G y p δ hδ] with U hU
  have hu:chord (actualFirstRawDressedMin432 G y p U i)<2:=(hU i).trans_le ((min_le_left _ _).trans (by norm_num))
  have hD:‖actualOldCompactLogVector432 (actualFirstRawDressedMin432 G y p U i)‖≤
      (Real.pi/2)*chord (actualFirstRawDressedMin432 G y p U i):=by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (rawTopNativeRawChordNonneg432 _))).mpr
    intro c
    rw [Real.norm_eq_abs]
    exact (actualOldCompactLogCoordLeAngle432 _ hu c).trans (actualOldCompactAngleLeChord432 _)
  have hlt:(Real.pi/2)*δ<ε:=by
    have h:=min_le_right (1:ℝ) (ε/(Real.pi+1))
    have he:δ*(Real.pi+1)≤ε:=(le_div_iff₀ (by positivity:0<Real.pi+1)).mp h
    nlinarith [Real.pi_pos]
  change dist _ (0:V)<ε
  rw [dist_zero_right]
  exact hD.trans_lt ((mul_lt_mul_of_pos_left (hU i) (by positivity [Real.pi_pos])).trans hlt)

theorem actualFirstRawDressedBankFlat432(y:Site m)(p:I→List Step):
    actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U0)=actualOldBasedFlatBank432:=by
  funext i j o a b
  unfold actualFirstBasedGroupMatrixBank432 actualFirstRawDressedBank432 actualFirstRawDressedPrelim432 actualOldPairGauge432 rawPair432
  simp only [rawTopNativeRawTransportFlat432,mul_one,inv_one,one_mul]
  rfl

theorem actualFirstRawDressedBankTendsto432(y:Site m)(p:I→List Step):
    Tendsto (fun U:Config n=>actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U))
      (𝓝 U0) (𝓝 (actualOldBasedFlatBank432 (I:=I))) :=by
  have h:Continuous (fun U:Config n=>actualFirstBasedGroupMatrixBank432 (actualFirstRawDressedBank432 G y p U)):=by
    apply continuous_pi;intro i
    apply continuous_pi;intro j
    apply continuous_pi;intro o
    apply continuous_pi;intro a
    apply continuous_pi;intro b
    unfold actualFirstBasedGroupMatrixBank432 actualFirstRawDressedBank432 actualFirstRawDressedPrelim432 actualOldPairGauge432 rawPair432
    let hp:=rawTopNativeRawTransportContinuous432 (G.site y (G.root y)) (p i)
    let hq:=rawTopNativeRawTransportContinuous432 (G.site y (G.root y)) (p j)
    let hw:=rawTopNativeRawTransportContinuous432 (G.site y i) (G.pairPath y i j o)
    have h0:=actualOldCompactFundamentalContinuous432.comp ((hp.mul hw).mul hq.inv)
    exact (continuous_apply b).comp ((continuous_apply a).comp h0)
  simpa only [actualFirstRawDressedBankFlat432] using h.continuousAt.tendsto (x:=U0)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawDressedMinCost432
#print axioms Step17Source.Occupied.Marked.actualFirstRawDressedLogTendsto432
#print axioms Step17Source.Occupied.Marked.actualFirstRawDressedBankTendsto432
