import Step05UnifiedCompactLogExpLocal432
import ActualFrameExpFirstTangent432
import ActualOldFramePathEntrySmooth432

/-! Same original compact log at identity has exactly the physical
Lie tangent of the actual SU2 curve. This is the local chart for actual
two ordered hard inserted link factors; no exp(a+b) replacement. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
local notation "V"=>Fin 3→ℝ
theorem actualFrameLieColorCoeffOld432(v:Fin 3→ℝ)(c:Fin 3):
    colorCoeff (actualFrameLie v) c=v c:=by
  unfold actualFrameLie
  rw [colorCoeff_sum]
  calc
    _=∑i:Fin 3,v i*(if c=i then 1 else 0):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [colorCoeff_smul,colorCoeff_basis]
    _=_:=by simp [mul_ite,eq_comm]


theorem actualFirstCompactLogLieTangent432(u:ℝ→SU2)(v:V)(h0:u 0=1)
    (hQ:∀i j,ContDiffAt ℝ ⊤ (fun t=>fundamental (u t) i j) 0)
    (hD:∀i j,HasDerivAt (fun t=>fundamental (u t) i j) (actualFrameLie v i j) 0):
    HasDerivAt (fun t=>actualOldCompactLogVector432 (u t)) v 0:=by
  let ℓ:=fun t=>actualOldCompactLogVector432 (u t)
  have hℓ:=actualOldCompactLogSmoothAtIdentity432 (0:ℝ) u h0 hQ
  have hz:ℓ 0=0:=by
    change actualOldCompactLogVector432 (u 0)=0
    rw [h0];ext c;simp [actualOldCompactLogVector432,angle,fund_one]
  let w:=deriv ℓ 0
  have hd:HasDerivAt ℓ w 0:=(hℓ.differentiableAt (by simp)).hasDerivAt
  have hre:ContinuousAt (fun t=>(fundamental (u t) 0 0).re) 0:=
    Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
  have hc:ContinuousAt (fun t=>chord (u t)) 0:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hc0:chord (u 0)=0:=by rw [chord,traceReal_eq,h0,fund_one];norm_num
  have hsmall:∀ᶠ t in 𝓝 (0:ℝ),chord (u t)<2:=hc.eventually_lt (continuousAt_const (x:=(0:ℝ))) (by norm_num [hc0])
  have he(i j:Fin 2):HasDerivAt (fun t=>fundamental (u t) i j) (actualFrameLie w i j) 0:=by
    have hExp:=actualFrameExpFirstTangent432 ℓ w hz (hasDerivAt_pi.mp hd) i j
    apply hExp.congr_of_eventuallyEq
    filter_upwards [hsmall] with t ht
    have h:=congrArg (fun U:SU2=>fundamental U i j) (actualOldCompactLogExp432 (u t) ht)
    rw [actualFrameExpGroupMatrix] at h
    exact h.symm
  have hLie:actualFrameLie w=actualFrameLie v:=by
    ext i j
    exact (he i j).unique (hD i j)
  have hw:w=v:=by
    funext c
    have h:=congrArg (fun M:Mat2=>colorCoeff M c) hLie
    simpa only [actualFrameLieColorCoeffOld432] using h
  simpa only [hw] using hd
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactLogLieTangent432
