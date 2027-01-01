import ActualOldNativeCpreDerivativeCap432
import ActualOldNativeFstarUniformDoubleLiftCap432
import ActualOldNativeFstarUniformDoubleBianchi432

/-! Actual arbitrary admitted sigma Cpre: same original Fstar
definition and literal Bianchi lift, γ=0; σfine,σout are true nonnegative parameters.
Entry and derivative caps fixed before L and every finer history. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set MeasureTheory

theorem actualOldNativeUniformCpreUniformCap432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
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
    0<v ∧
    (∀p∈actualHistoryComplexBox432 v,∀a b,‖actualC3FromDefect F 0 p a b‖≤Real.exp (6*v)*M)∧
    ∀p∈actualHistoryComplexBox432 (v/2),∀a b,
      ‖fderiv ℂ (fun q=>actualC3FromDefect F 0 q a b) p‖≤8*(Real.exp (6*v)*M)/v:=by
  let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
    (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' 0 C)
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  let v:=actualOldNativeDoubleLiftWidth432 w
  let M:=actualOldNativeDoubleLiftCap432 w (actualOldNativeFstarUniformConstant432 J step.J κmin σ σ' w) D
  have hB:=actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' 0 hmin hκ hκs hσ hσ' C
  have hw:0<w:=hB.1
  have hv:0<v:=actualOldNativeDoubleLiftWidthPositive432 w hw
  have hvw:v≤w:=actualOldNativeDoubleLiftWidthLe432 w hw
  have hPrice:∀p∈actualHistoryComplexBox432 v,∀I J,‖histDoubleBianchiLift F p I J‖≤M:=
    fun p hp I J'=>actualOldNativeFstarUniformDoubleLiftCap432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' 0 hmin hκ hκs hσ hσ' C w hw le_rfl D hD hDen p hp I J'
  have hAnal:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 v):=
    fun I J p hp=>hB.2.2.2.1 I J p (actualOldNativeThinBoxMono432 _ _ hvw p hp)
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 v:=by
    intro i;simp;exact ⟨by positivity,hv⟩
  let I:HistFace 3:=⟨{0,1,2},by decide⟩
  have hM:0≤M:=(norm_nonneg _).trans (hPrice 0 h0 I I)
  exact ⟨hv,fun p hp a b=>actualOldNativeCpreEntryCap432 F v M hv.le hM hPrice p hp a b,
    fun p hp a b=>actualOldNativeCpreDerivativeCap432 F v M hv hM hAnal hPrice p hp a b⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeUniformCpreUniformCap432
