import Step05ActualNativeRawX0Action432
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual log derivative on the identity chart: derivative
of the literal quaternion read, through the actual sinc-vector
local inverse. No differentiation of angle/sin. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
open scoped Matrix ContDiff Topology BigOperators
open Filter
noncomputable section
local notation "V" => Fin 3→ℝ

theorem actualOldCompactLogReadDerivative432(u:ℝ→SU2)(h0:u 0=1)
    (hQ:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s) i j) 0):
    deriv (fun s=>actualOldCompactLogVector432 (u s)) 0=
      deriv (fun s=>actualOldQuaternionRead432 (u s)) 0:=by
  let z:=fun s:ℝ=>actualOldCompactLogVector432 (u s)
  have hz:ContDiffAt ℝ ⊤ z 0:=actualOldCompactLogSmoothAtIdentity432 0 u h0 hQ
  have hz0:z 0=0:=by rw [show z 0=actualOldCompactLogVector432 1 by simp [z,h0]];ext c;simp [actualOldCompactLogVector432,angle,fund_one]
  have hd:HasDerivAt z (deriv z 0) 0:=(hz.differentiableAt (by simp)).hasDerivAt
  have hs:HasFDerivAt actualOldSincVector432 (ContinuousLinearMap.id ℝ V) (z 0):=by
    rw [hz0];exact actualOldSincVectorDeriv432
  have hdcomp:HasDerivAt (fun s=>actualOldSincVector432 (z s)) (deriv z 0) 0:=by
    simpa [Function.comp_def] using hs.comp_hasDerivAt 0 hd
  have hre:ContinuousAt (fun s=>(fundamental (u s) 0 0).re) 0:=
    Complex.continuous_re.continuousAt.comp (hQ 0 0).continuousAt
  have hc:ContinuousAt (fun s=>chord (u s)) 0:=by
    simp only [chord,traceReal_eq]
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
  have hc0:chord (u 0)=0:=by rw [h0,chord,traceReal_eq,fund_one];norm_num
  have hsmall:∀ᶠ s in 𝓝 (0:ℝ),chord (u s)<2:=hc.eventually_lt continuousAt_const (by norm_num [hc0])
  have he:(fun s=>actualOldQuaternionRead432 (u s))=ᶠ[𝓝 0](fun s=>actualOldSincVector432 (z s)):=by
    filter_upwards [hsmall] with s hs
    have hh:=congrArg actualOldQuaternionRead432 (actualOldCompactLogExp432 (u s) hs)
    rw [actualOldSincVectorRead432] at hh
    exact hh.symm
  exact (hdcomp.congr_of_eventuallyEq he).deriv.symm

theorem actualOldQuaternionReadExpDerivative432(z:ℝ→V)(hz:ContDiffAt ℝ ⊤ z 0)(hz0:z 0=0):
    deriv (fun s=>actualOldQuaternionRead432 (actualFrameExpGroup (z s))) 0=deriv z 0:=by
  have hd:HasDerivAt z (deriv z 0) 0:=(hz.differentiableAt (by simp)).hasDerivAt
  have hs:HasFDerivAt actualOldSincVector432 (ContinuousLinearMap.id ℝ V) (z 0):=by
    rw [hz0];exact actualOldSincVectorDeriv432
  have hh:HasDerivAt (fun s=>actualOldSincVector432 (z s)) (deriv z 0) 0:=by
    simpa [Function.comp_def] using hs.comp_hasDerivAt 0 hd
  simpa only [actualOldSincVectorRead432] using hh.deriv
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogReadDerivative432
#print axioms Step17Source.Occupied.HardTwo.actualOldQuaternionReadExpDerivative432
