import ActualOldNativeUniformCpreUniformCap432
import ActualOldNativeEntryDisplacementFromDerivative432
import ActualOldNativeFstarUniformDoubleBianchi432

/-! Actual arbitrary admitted sigma Cpre: same original Fstar
definition and literal Bianchi lift, γ=0; σfine,σout are true nonnegative parameters.
Entry and derivative caps fixed before L and every finer history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set MeasureTheory

theorem actualOldNativeUniformCpreRealDisplacement432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ':ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' 0 C)
    let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
    let v:=actualOldNativeDoubleLiftWidth432 w
    let M:=actualOldNativeDoubleLiftCap432 w (actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w) D
    ∀p:HistMomentum,(∀i,|(p i).re|≤Real.pi ∧ (p i).im=0)→∀a b,
      ‖actualC3FromDefect F 0 p a b-actualC3FromDefect F 0 0 a b‖≤(8*(Real.exp (6*v)*M)/v)*‖p‖:=by
  let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
    (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' 0 C)
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  let v:=actualOldNativeDoubleLiftWidth432 w
  let M:=actualOldNativeDoubleLiftCap432 w (actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w) D
  have hC:=actualOldNativeUniformCpreUniformCap432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' hmin hκ hκs hσ hσ' C D hD hDen
  have hB:=actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' 0 hmin hκ hκs hσ hσ' C
  have hw:0<w:=hB.1
  have hv:0<v:=hC.1
  have hvw:v≤w:=actualOldNativeDoubleLiftWidthLe432 w hw
  have hAnal:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 (v/2)):=
    fun I J p hp=>hB.2.2.2.1 I J p (actualOldNativeThinBoxMono432 _ _ (by linarith) p hp)
  change ∀p:HistMomentum,(∀i,|(p i).re|≤Real.pi ∧ (p i).im=0)→∀a b,
    ‖actualC3FromDefect F 0 p a b-actualC3FromDefect F 0 0 a b‖≤(8*(Real.exp (6*v)*M)/v)*‖p‖
  intro p hp a b
  exact actualOldNativeEntryDisplacementFromDerivative432 (fun q=>actualC3FromDefect F 0 q a b)
    (v/2) _ (by positivity) (fun q hq=>actualOldNativeC3FromDefectDifferentiable432 F 0 (v/2) hAnal q hq a b)
    (fun q hq=>hC.2.2 q hq a b) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeUniformCpreRealDisplacement432
