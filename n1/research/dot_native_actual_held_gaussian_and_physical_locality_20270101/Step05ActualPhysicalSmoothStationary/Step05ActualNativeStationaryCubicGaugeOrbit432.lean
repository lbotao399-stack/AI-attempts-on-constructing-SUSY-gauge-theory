import Step05ActualNativeCubicStationaryComposition432
import Step05ActualNativeFiniteOrderLineCoefficient432
import Step05ActualNativeHessianPolarStationary432

/-! Cubic scalar gauge-orbit receiver, with genuine stationary mixed
Hessian obtained by polarization. The prescribed orbit must be the
physical orbit in the eventual source client; no Ward identity is
assumed for its Taylor coefficients. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Topology BigOperators
open Filter
variable {X:Type}[NormedAddCommGroup X][NormedSpace ℝ X]
theorem rawTopNativeStationaryCubicGaugeOrbit432
    (F:X→ℝ)(c:ℝ→X)(v w:X)
    (hF:ContDiffAt ℝ 3 F 0)(hc:ContDiffAt ℝ 3 c 0)(hc0:c 0=0)
    (hc1:iteratedFDeriv ℝ 1 c 0 (fun _=>1)=w)
    (hFirst:iteratedFDeriv ℝ 1 F 0=0)
    (hStationary:let u:=iteratedFDeriv ℝ 2 c 0 (fun _=>1)
      iteratedFDeriv ℝ 2 F 0 (fun _=>w+u)=
        iteratedFDeriv ℝ 2 F 0 (fun _=>w)+iteratedFDeriv ℝ 2 F 0 (fun _=>u))
    (hOrbit:(F∘c)=ᶠ[𝓝 (0:ℝ)]fun s=>F (s•v)):
    iteratedFDeriv ℝ 3 F 0 (fun _=>w)=iteratedFDeriv ℝ 3 F 0 (fun _=>v):=by
  let u:=iteratedFDeriv ℝ 2 c 0 (fun _=>1)
  have hh:=rawTopNativeTwoHessianStationary432 F hF w u hStationary
  have h2:∀a:Fin 2→X,((a 0=iteratedFDeriv ℝ 1 c 0 (fun _=>1)∧a 1=u)∨
      (a 1=iteratedFDeriv ℝ 1 c 0 (fun _=>1)∧a 0=u))→iteratedFDeriv ℝ 2 F 0 a=0:=by
    intro a ha
    rw [hc1] at ha
    rcases ha with ha|ha
    · have he:a=![w,u]:=by funext i;fin_cases i <;> simp [ha.1,ha.2]
      rw [he]
      exact hh.1
    · have he:a=![u,w]:=by funext i;fin_cases i <;> simp [ha.1,ha.2]
      rw [he]
      exact hh.2
  have h3:=rawTopNativeCubicStationaryComposition432 F c hc0 hF hc hFirst h2
  rw [hc1] at h3
  have he:iteratedFDeriv ℝ 3 (F∘c) 0=iteratedFDeriv ℝ 3 (fun s:ℝ=>F (s•v)) 0:=
    (hOrbit.iteratedFDeriv ℝ 3).eq_of_nhds
  rw [←h3,he,rawTopNativeFiniteOrderIteratedFDerivLineAtZero432 F v 3 hF]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeStationaryCubicGaugeOrbit432
