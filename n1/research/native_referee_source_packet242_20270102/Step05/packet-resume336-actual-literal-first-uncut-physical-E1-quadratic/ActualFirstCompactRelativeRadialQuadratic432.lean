import ActualFirstPhysicalChordRadialQuadratic432
import ActualFirstCompactRelativeTangent432

/-! Exact original compact bond relative Wilson cost through degree2:
same physical coarse link and inverse chosen predictor. The actual
normalized color residual is v-w, not an independently fitted E1. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix Topology
open Filter
noncomputable section

theorem actualFirstCompactRelativeRadialQuadratic432(U Q:ℝ→SU2)(v w:Fin 3→ℝ)
    (hU0:U 0=1)(hQ0:Q 0=1)
    (hU:∀i j,HasDerivAt (fun t=>fundamental (U t) i j) (actualFrameLie v i j) 0)
    (hQ:∀i j,HasDerivAt (fun t=>fundamental (Q t) i j) (actualFrameLie w i j) 0):
    Tendsto (fun t:ℝ=>(1-(1/2:ℝ)*traceReal (fundamental (U t*(Q t)⁻¹)))/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑c:Fin 3,(v c-w c)^2)):=by
  exact actualFirstPhysicalChordRadialQuadratic432 (fun t=>U t*(Q t)⁻¹) (v-w)
    (by simp [hU0,hQ0]) (actualFirstCompactRelativeEntryTangent432 U Q v w hU0 hQ0 hU hQ)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactRelativeRadialQuadratic432
