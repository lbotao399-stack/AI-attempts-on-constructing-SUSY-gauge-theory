import Step05UnifiedCompactLogSmooth432

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open Filter
open scoped ContDiff Topology Matrix
noncomputable section
local notation "V" => Fin 3 → ℝ

theorem actualOldFrameExpZero432:actualFrameExpGroup (0:V)=1:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup 0)=fundamental 1
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,fund_one]
  have hzero:actualFrameCosSeries 0=1:=by simpa using actualFrameCosSquareEval 0
  simp [hzero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat]

theorem actualOldCompactLogExpLocal432:
    (fun v:V=>actualOldCompactLogVector432 (actualFrameExpGroup v))=ᶠ[𝓝 0] id:=by
  let u:=actualFrameExpGroup
  have h0:u (0:V)=1:=actualOldFrameExpZero432
  have hQ:∀i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a) i j) 0:=by
    intro i j
    simp only [u,actualFrameExpGroupMatrix]
    exact (actualFrameExpEntrySmooth432 i j).contDiffAt
  have hlog:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hQ
  have hz:actualOldCompactLogVector432 (u 0)=0:=by
    rw [h0]; ext c; simp [actualOldCompactLogVector432,angle,fund_one]
  have hv:Tendsto (fun v=>actualOldCompactLogVector432 (u v)) (𝓝 0) (𝓝 0):=by
    simpa [hz] using hlog.continuousAt.tendsto
  have hre:ContinuousAt (fun a=>(fundamental (u a) 0 0).re) 0:=
    Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
  have hc:ContinuousAt (fun a=>chord (u a)) 0:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hc0:chord (u 0)=0:=by rw [chord,traceReal_eq,h0,fund_one];norm_num
  have hsmall:∀ᶠ v in 𝓝 (0:V),chord (u v)<2:=hc.eventually_lt continuousAt_const (by norm_num [hc0])
  obtain ⟨χ,_,_,hχ⟩:=actualOldCompactLogLocalInverse432
  filter_upwards [hχ,hv.eventually hχ,hsmall] with v ha hb hc
  change actualOldCompactLogVector432 (u v)=v
  have he:=congrArg actualOldQuaternionRead432 (actualOldCompactLogExp432 (u v) hc)
  rw [actualOldSincVectorRead432] at he
  have he':actualOldQuaternionRead432 (u v)=actualOldSincVector432 v:=actualOldSincVectorRead432 v
  rw [he'] at he
  rw [←hb,he,ha]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameExpZero432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogExpLocal432
