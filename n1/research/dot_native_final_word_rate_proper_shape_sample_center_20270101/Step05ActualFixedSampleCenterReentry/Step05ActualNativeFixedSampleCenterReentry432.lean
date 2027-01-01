import Step05ActualNativeFixedSampleCenter432
import Step05ActualNativeRawRootedFlat432

/-! Exact physical raw-rooted finite samples reenter the common fixed
center branch by their actual compact logarithms. Radius depends only
on literal sample-draw type, not on number of physical sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators ContDiff Topology
open Filter
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
local notation "D" => Fin JN→Box
local notation "S" => D→(Fin 3→ℝ)

theorem rawTopNativeFixedSampleCenterPhysicalReentry432
    (rad:ℝ)(ψ:S→(Fin 3→ℝ))
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (ψ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (ψ v))
    (U:A→Config n)(x:A)(y:Site m)
    (h0:∀d:D,rawRootedMin432 G (U x) y (rawTopOriginalCenterSample432 G y d)=1)
    (hQ:∀(d:D)(i j:Fin 2),ContDiffAt ℝ ⊤
      (fun a=>fundamental (rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d)) i j) x):
    let ell:=fun a:A=>fun d:D=>actualOldCompactLogVector432 (rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d))
    ell x=0∧ContDiffAt ℝ ⊤ ell x∧∀ᶠ a in 𝓝 x,
      rawTopOriginalCenter432 G rad (U a) y=actualFrameExpGroup (ψ (ell a))∧
      rawTopOriginalCenterCondition432 G rad (U a) y (rawTopOriginalCenter432 G rad (U a) y):=by
  intro ell
  let u:=fun a:A=>fun d:D=>rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d)
  have hEll0:ell x=0:=by
    funext d i
    change actualOldCompactLogVector432 (u x d) i=0
    rw [show u x d=1 from h0 d]
    simp [actualOldCompactLogVector432,angle,fund_one]
  have hEll:ContDiffAt ℝ ⊤ ell x:=by
    apply contDiffAt_pi.mpr
    intro d
    exact actualOldCompactLogSmoothAtIdentity432 x (u · d) (h0 d) (hQ d)
  have hExp:∀ᶠ a in 𝓝 x,∀d:D,rawTopNativeFixedSampleExp432 (ell a) d=u a d:=by
    apply eventually_all.2
    intro d
    have hch:ContinuousAt (fun a=>chord (u a d)) x:=by
      simp only [chord,traceReal_eq]
      have hre:=Complex.continuous_re.continuousAt.comp (hQ d 0 0).continuousAt
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
    have hch0:chord (u x d)=0:=by rw [show u x d=1 from h0 d,chord,traceReal_eq,fund_one];norm_num
    filter_upwards [hch.eventually_lt continuousAt_const (show chord (u x d)<2 by rw [hch0];norm_num)] with a ha
    exact actualOldCompactLogExp432 (u a d) ha
  have ht:Tendsto ell (𝓝 x) (𝓝 (0:S)):=by simpa only [hEll0] using hEll.continuousAt.tendsto
  refine ⟨hEll0,hEll,?_⟩
  filter_upwards [ht.eventually hUnique,hExp] with a hUni hE
  have hsame(c:SU2):actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad (ell a) c↔
      rawTopOriginalCenterCondition432 G rad (U a) y c:=by
    unfold actualOldCompactCenterCondition432 rawTopOriginalCenterCondition432
    simp_rw [hE]
    rfl
  have hU:∃!c:SU2,rawTopOriginalCenterCondition432 G rad (U a) y c:=
    ⟨actualFrameExpGroup (ψ (ell a)),(hsame _).mp hUni.1,fun c hc=>hUni.2 c ((hsame _).mpr hc)⟩
  have hR:=rawTopOriginalCenter_spec432 G rad (U a) y hU
  exact ⟨hUni.2 _ ((hsame _).mpr hR),hR⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedSampleCenterPhysicalReentry432
