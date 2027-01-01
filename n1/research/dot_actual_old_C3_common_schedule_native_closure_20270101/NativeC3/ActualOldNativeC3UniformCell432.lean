import ActualOldNativeC3FromDefectSeam432
import ActualOldNativeFstarUniformComplexSeam432
import ActualOldNativeDoubleLiftSeam432
import ActualOldNativeC3FromDefectDifferentiable432
import ActualOldNativeFstarUniformDoubleBianchi432

/-! Direct literal actual old C3 holomorphic entry derivative
and genuine local seam on the same full before-L Fstar box.
No arbitrary periodic B or numerical source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeC3UniformCell432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
    let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
    0<w ∧
    (∀p∈actualHistoryComplexBox432 w,∀a b,DifferentiableAt ℂ (fun q=>actualOrdinaryC3 S step row q a b) p)∧
    ActualOldNativeMatrixSeam432 (actualOrdinaryC3 S step row) w:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  let F:=actualOrdinaryFstar S step row
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  have hB:=actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ3 hmin hκ hκs hσ hσ' C
  have hw:0<w:=hB.1
  have hwπ:w<Real.pi:=hB.2.1
  have hAnal:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) (actualHistoryComplexBox432 w):=by
    intro I J' p hp
    have h:=actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl p hp
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp h) I)) J'
  have hFSeam:=actualOldNativeFstarUniformComplexSeam432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl
  have hBS:=actualOldNativeDoubleLiftSeam432 F w hw hwπ hAnal
    (fun I J p axis hp hq=>congrArg (fun M=>M I J) (hFSeam p axis hp hq))
  have hSeam:ActualOldNativeMatrixSeam432 (histDoubleBianchiLift F) w:=by
    intro p axis hp hq
    ext I J
    exact hBS I J p axis hp hq
  exact ⟨hw,fun p hp a b=>actualOldNativeC3FromDefectDifferentiable432 F γ3 w hB.2.2.2.1 p hp a b,
    actualOldNativeC3FromDefectSeam432 F γ3 w hSeam⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3UniformCell432
