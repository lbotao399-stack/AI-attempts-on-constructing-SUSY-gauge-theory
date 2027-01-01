import Step05ReboundCompactCenterIFT432

/-! Local IFT root is the unique entire compact small-chord
center, not just unique among continuous selected candidates.
The actual log-coordinate cap handles every candidate. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open Filter
open scoped ContDiff Topology Matrix BigOperators
noncomputable section
local notation "V" => Fin 3 → ℝ
variable {A:Type}[NormedAddCommGroup A][NormedSpace ℝ A][CompleteSpace A]
variable {D:Type}[Fintype D][Nonempty D]

def actualOldCompactCenterCondition432 (u:A→D→SU2)(rad:ℝ)(a:A)(c:SU2):Prop:=
  chord c<rad ∧ (∀d,chord (c*u a d)<2) ∧
  (∀i:Fin 3,(∑d,actualOldCompactLogVector432 (c*u a d) i)=0)

theorem actualOldCompactCenterSmallUnique432 (u:A→D→SU2)(x:A)
    (h0:∀d,u x d=1)(hQ:∀d i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (u a d) i j) x):
    ∃rad:ℝ,0<rad ∧ ∃ψ:A→V,ψ x=0∧ContDiffAt ℝ ⊤ ψ x∧
      (∀ᶠ a in 𝓝 x,actualOldCompactCenterCondition432 u rad a (actualFrameExpGroup (ψ a))∧
        ∀c:SU2,actualOldCompactCenterCondition432 u rad a c→c=actualFrameExpGroup (ψ a)):=by
  obtain ⟨ψ,hψ0,hψ,hEq,_,hUnique⟩:=actualOldCompactCenterIFT432 u x h0 hQ
  obtain ⟨ρ,hρ,hb⟩:=Metric.mem_nhds_iff.mp hUnique
  let rad:=min 1 (ρ/Real.pi)
  have hr:0<rad:=lt_min (by norm_num) (div_pos hρ Real.pi_pos)
  have hr2:rad≤1:=min_le_left _ _
  have hrρ:rad≤ρ/Real.pi:=min_le_right _ _
  let c:=fun a:A=>actualFrameExpGroup (ψ a)
  have hc0:c x=1:=by simp [c,hψ0,actualOldFrameExpZero432]
  have hc:∀i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (c a) i j) x:=by
    intro i j
    have h:ContDiff ℝ ⊤ (fun v:V=>fundamental (actualFrameExpGroup v) i j):=by
      simp only [actualFrameExpGroupMatrix];exact actualFrameExpEntrySmooth432 i j
    exact h.contDiffAt.comp x hψ
  have hch:ContinuousAt (fun a=>chord (c a)) x:=by
    simp only [chord,traceReal_eq]
    have hre:=Complex.continuous_re.continuousAt.comp (hc 0 0).continuousAt
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hch0:chord (c x)=0:=by rw [chord,traceReal_eq,hc0,fund_one];norm_num
  have hcr:∀ᶠ a in 𝓝 x,chord (c a)<rad:=hch.eventually_lt continuousAt_const (by rwa [hch0])
  have hs:∀ᶠ a in 𝓝 x,∀d,chord (c a*u a d)<2:=by
    apply eventually_all.2
    intro d
    have hm:∀i j,ContDiffAt ℝ ⊤ (fun a=>fundamental (c a*u a d) i j) x:=by
      intro i j
      simp only [fund_mul,Matrix.mul_apply]
      exact ContDiffAt.sum (fun k _=>(hc i k).mul (hQ d k j))
    have hch':ContinuousAt (fun a=>chord (c a*u a d)) x:=by
      simp only [chord,traceReal_eq]
      have hre:=Complex.continuous_re.continuousAt.comp (hm 0 0).continuousAt
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
    have hz:chord (c x*u x d)=0:=by rw [hc0,h0,one_mul,chord,traceReal_eq,fund_one];norm_num
    exact hch'.eventually_lt continuousAt_const (by norm_num [hz])
  refine ⟨rad,hr,ψ,hψ0,hψ,?_⟩
  filter_upwards [hEq,hcr,hs,Metric.ball_mem_nhds x hρ] with a ha hca hsa hax
  constructor
  · refine ⟨hca,hsa,fun i=>?_⟩
    simpa [actualOldCompactCenterEquation432,Finset.sum_apply] using congrFun ha i
  · intro q hq
    have hq2:chord q<2:=hq.1.trans_le (hr2.trans (by norm_num))
    let v:=actualOldCompactLogVector432 q
    have hqexp:actualFrameExpGroup v=q:=actualOldCompactLogExp432 q hq2
    have hv:‖v‖≤angle q:=(pi_norm_le_iff_of_nonneg (Real.arccos_nonneg _)).2
      (fun i=>by simpa [Real.norm_eq_abs,v,angle] using actualOldCompactLogCoordLeAngle432 q hq2 i)
    have hva:angle q≤(Real.pi/2)*chord q:=actualOldCompactAngleLeChord432 q
    have hrad:Real.pi*rad≤ρ:=by simpa [mul_comm] using (le_div_iff₀ Real.pi_pos).mp hrρ
    have hvρ:‖v‖<ρ:=by
      have hm:=mul_lt_mul_of_pos_left hq.1 (show 0<Real.pi/2 by positivity)
      nlinarith [hv,hva,hrad,hρ]
    have hp:(a,v)∈Metric.ball (x,0) ρ:=by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hax,by simpa using hvρ⟩
    have hF:actualOldCompactCenterEquation432 u (a,v)=0:=by
      ext i
      simpa [actualOldCompactCenterEquation432,hqexp] using hq.2.2 i
    have hψv:ψ a=v:=(hb hp).mp hF
    rw [hψv,hqexp]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactCenterSmallUnique432
