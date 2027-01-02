import Step05ActualNativeFixedSampleCenterReentry432
import Step05ActualNativeFixedCompactLogUniformPrice432
import Step05ActualNativeFinitePiLocalJetCap432

/-! Exact physical raw-rooted finite samples reenter the common fixed
center branch by their actual compact logarithms. Radius depends only
on literal sample-draw type, not on number of physical sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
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

def rawTopNativeFixedCenterPriceConst432 {D0:Type}[Fintype D0]
    (φ:(D0→(Fin 3→ℝ))→(Fin 3→ℝ))(hφ:ContDiffAt ℝ ⊤ φ 0):ℝ:=
  Classical.choose (rawTopNativeFixedOuterUniformPrice432
    (fun v=>rawTopNativeFixedColorFactor432 true (φ v)) 0
    ((rawTopNativeFixedColorFactorSmooth432 true).contDiffAt.comp _ hφ))*
  Classical.choose rawTopNativeFixedCompactLogUniformPrice432

theorem rawTopNativeFixedSampleCenterUniformPrice432 (φ:S→(Fin 3→ℝ)) (hφ0:φ 0=0)
    (hφ:ContDiffAt ℝ ⊤ φ 0) (rad:ℝ)
    (hUnique:∀ᶠ v in 𝓝 (0:S),actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v (actualFrameExpGroup (φ v))∧
      ∀c:SU2,actualOldCompactCenterCondition432 rawTopNativeFixedSampleExp432 rad v c→c=actualFrameExpGroup (φ v)):
    1≤rawTopNativeFixedCenterPriceConst432 φ hφ∧∀(U:A→Config n)(x:A)(y:Site m),
      (∀d:D,rawRootedMin432 G (U x) y (rawTopOriginalCenterSample432 G y d)=1)→
      (∀d:D,ContDiffAt ℝ ⊤ (fun a=>fundamental (rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d))) x)→
      ∀B:ℝ,1≤B→(∀d:D,∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k
        (fun a=>fundamental (rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d))) x‖≤B^k)→
      fundamental (rawTopOriginalCenter432 G rad (U x) y)=1∧
      ContDiffAt ℝ ⊤ (fun a=>fundamental (rawTopOriginalCenter432 G rad (U a) y)) x∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 4 →  ‖iteratedFDeriv ℝ k
        (fun a=>fundamental (rawTopOriginalCenter432 G rad (U a) y)) x‖≤(rawTopNativeFixedCenterPriceConst432 φ hφ*B)^k:=by
  let C0:=Classical.choose rawTopNativeFixedCompactLogUniformPrice432
  obtain ⟨hC0,hLog⟩:=Classical.choose_spec rawTopNativeFixedCompactLogUniformPrice432
  let F:=fun v:S=>rawTopNativeFixedColorFactor432 true (φ v)
  have hF:ContDiffAt ℝ ⊤ F 0:=(rawTopNativeFixedColorFactorSmooth432 true).contDiffAt.comp _ hφ
  let C1:=Classical.choose (rawTopNativeFixedOuterUniformPrice432 F 0 hF)
  obtain ⟨hC1,hFcap⟩:=Classical.choose_spec (rawTopNativeFixedOuterUniformPrice432 F 0 hF)
  have hConst:rawTopNativeFixedCenterPriceConst432 φ hφ=C1*C0:=rfl
  rw [hConst]
  refine ⟨by nlinarith,?_⟩
  intro U x y h0 hQ B hB hJet
  let u:=fun a:A=>fun d:D=>rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d)
  let ell:=fun a:A=>fun d:D=>actualOldCompactLogVector432 (u a d)
  have hQE:∀(d:D)(i j:Fin 2),ContDiffAt ℝ ⊤ (fun a=>fundamental (u a d) i j) x:=by
    intro d i j
    exact (rawTopNativeMat2EntryCLM432 i j).contDiff.contDiffAt.comp _ (hQ d)
  obtain ⟨he0,he,heq⟩:=rawTopNativeFixedSampleCenterPhysicalReentry432 G rad φ hUnique U x y h0 hQE
  have hE:∀ j : ℕ, 1 ≤ j → j ≤ 4 →  ‖iteratedFDeriv ℝ j ell x‖≤(C0*B)^j:=by
    intro j hj hj4
    apply rawTopNativeFinitePiLocalJetCap432 ell j x _ (by positivity) (he.of_le (by simp))
    intro d
    exact hLog A (fun a=>u a d) x (h0 d) (hQ d) B hB (hJet d) j hj hj4
  have hg:(fun a=>fundamental (rawTopOriginalCenter432 G rad (U a) y))=ᶠ[𝓝 x] (F∘ell):=by
    filter_upwards [heq] with a ha
    simp [ha.1,F,ell,u,rawTopNativeFixedColorFactor432]
  have hS:ContDiffAt ℝ ⊤ (F∘ell) x:=by
    have hh:=hF
    rw [←he0] at hh
    exact hh.comp _ he
  have hflat:fundamental (rawTopOriginalCenter432 G rad (U x) y)=1:=by
    have hh:=hg.self_of_nhds
    change fundamental (rawTopOriginalCenter432 G rad (U x) y)=F (ell x) at hh
    have he0':ell x=0:=he0
    rw [hh,he0']
    simp [F,hφ0,rawTopNativeFixedColorFactor432,actualOldFrameExpZero432,fund_one]
  refine ⟨hflat,hS.congr_of_eventuallyEq hg,?_⟩
  intro k hk hk4
  have hh:=hFcap A ell x he0 he (C0*B) (by nlinarith) hE k hk hk4
  have hg':iteratedFDeriv ℝ k (fun a=>fundamental (rawTopOriginalCenter432 G rad (U a) y)) x=
      iteratedFDeriv ℝ k (F∘ell) x:=(hg.iteratedFDeriv (𝕜:=ℝ) k).self_of_nhds
  rw [hg']
  exact hh.trans_eq (by ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFixedSampleCenterUniformPrice432
