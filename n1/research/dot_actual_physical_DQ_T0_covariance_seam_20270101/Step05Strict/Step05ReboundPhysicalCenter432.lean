import Step05ReboundCompactCenterSmallUnique432
import Step05ActualOriginalCenteredJointNoiseDirect432

/-! Original raw center selector is the actual finite compact
center IFT root, provided the SAME registered physical raw site
samples are entrywise smooth and flat. No fallback branch. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
open Filter
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
set_option autoImplicit false
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]

theorem rawTopOriginalCenterPhysicalSmooth432(U:A→Config n)(x:A)(y:Site m)
    (h0:∀d:Fin JN→Box,rawRootedMin432 G (U x) y (rawTopOriginalCenterSample432 G y d)=1)
    (hQ:∀(d:Fin JN→Box)(i j:Fin 2),ContDiffAt ℝ ⊤
      (fun a=>fundamental (rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d)) i j) x):
    ∃rad:ℝ,0<rad ∧ ∃ψ:A→(Fin 3→ℝ),ψ x=0∧ContDiffAt ℝ ⊤ ψ x∧
      (∀ᶠ a in 𝓝 x,rawTopOriginalCenter432 G rad (U a) y=actualFrameExpGroup (ψ a)):=by
  let u:=fun a:A=>fun d:Fin JN→Box=>rawRootedMin432 G (U a) y (rawTopOriginalCenterSample432 G y d)
  obtain ⟨rad,hr,ψ,hψ0,hψ,huniq⟩:=actualOldCompactCenterSmallUnique432 u x h0 hQ
  refine ⟨rad,hr,ψ,hψ0,hψ,?_⟩
  filter_upwards [huniq] with a ha
  have hsame:∀q,actualOldCompactCenterCondition432 u rad a q↔
      rawTopOriginalCenterCondition432 G rad (U a) y q:=fun q=>Iff.rfl
  have hU:∃!q:SU2,rawTopOriginalCenterCondition432 G rad (U a) y q:=
    ⟨actualFrameExpGroup (ψ a),(hsame _).mp ha.1,fun q hq=>ha.2 q ((hsame _).mpr hq)⟩
  exact ha.2 _ ((hsame _).mpr (rawTopOriginalCenter_spec432 G rad (U a) y hU))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalCenterPhysicalSmooth432
