import Step05UnifiedCompactLogChart432

/-! Original compact logarithm is smooth at identity for every
entrywise smooth actual SU(2) curve or multivariate family.
The angle/sin formula is never differentiated at angle zero. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
local notation "V" => Fin 3 → ℝ
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A]

theorem actualOldCompactLogSmoothAtIdentity432(x:A)(u:A→SU2)(h0:u x=1)
    (hQ:∀i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a) i j) x):
    ContDiffAt ℝ ⊤ (fun a=>actualOldCompactLogVector432 (u a)) x:=by
  have hre:ContDiffAt ℝ ⊤ (fun a=>(fundamental (u a) 0 0).re) x:=
    Complex.reCLM.contDiff.contDiffAt.comp _ (hQ 0 0)
  have hRead:ContDiffAt ℝ ⊤ (fun a=>actualOldQuaternionRead432 (u a)) x:=by
    apply contDiffAt_pi'
    intro c
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hQ 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hQ 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hQ 0 0)
  have hRead0:actualOldQuaternionRead432 (u x)=0:=by
    rw [h0]
    funext c
    fin_cases c <;> simp [actualOldQuaternionRead432,fund_one]
  have hre0:(fundamental (u x) 0 0).re=1:=by simp [h0,fund_one]
  have hθ:ContinuousAt (fun a=>angle (u a)) x:=Real.continuous_arccos.continuousAt.comp hre.continuousAt
  have hθ0:angle (u x)=0:=by rw [angle,hre0,Real.arccos_one]
  have hθT:Tendsto (fun a=>angle (u a)) (𝓝 x) (𝓝 0):=by simpa [hθ0] using hθ.tendsto
  have hc:ContinuousAt (fun a=>chord (u a)) x:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre.continuousAt))
  have hc0:chord (u x)=0:=by simp [chord,traceReal_eq,hre0]
  have hcT:∀ᶠ a in 𝓝 x,chord (u a)<2:=hc.eventually_lt (continuousAt_const (x:=x)) (by norm_num [hc0])
  have hv:Tendsto (fun a=>actualOldCompactLogVector432 (u a)) (𝓝 x) (𝓝 (0:V)):=by
    apply tendsto_pi_nhds.2
    intro c
    change Tendsto (fun a=>actualOldCompactLogVector432 (u a) c) (𝓝 x) (𝓝 0)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun a=>abs_nonneg _)) _ hθT
    filter_upwards [hcT] with a ha
    exact actualOldCompactLogCoordLeAngle432 (u a) ha c
  obtain ⟨χ,hχ,_,hχInv⟩:=actualOldCompactLogLocalInverse432
  have hχRead:ContDiffAt ℝ ⊤ (fun a=>χ (actualOldQuaternionRead432 (u a))) x:=by
    have hh:ContDiffAt ℝ ⊤ χ (actualOldQuaternionRead432 (u x)):=by rwa [hRead0]
    exact hh.comp x hRead
  apply hχRead.congr_of_eventuallyEq
  filter_upwards [hv.eventually hχInv,hcT] with a ha hb
  have hread:=congrArg actualOldQuaternionRead432 (actualOldCompactLogExp432 (u a) hb)
  rw [actualOldSincVectorRead432] at hread
  rw [←hread]
  exact ha.symm
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogSmoothAtIdentity432
