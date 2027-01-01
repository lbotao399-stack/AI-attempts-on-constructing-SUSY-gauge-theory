import ActualOldNativeFstarUniformSigned432
import ActualOldNativeFstarUniformRealitySharp432
import ActualOldNativeFstarUniformDoubleBianchi432
import ActualHistoryC3LiteralFactor432

/-! Direct actual original C3 double factor on the genuine before-L
complex box. Actual Fstar closure, real reflection, sharp and signed
covariance supplied by same adjacent chronological histories. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

theorem actualOldNativeC3UniformLiteralFactor432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
    histDnextStar 2 p*actualOrdinaryC3 S step row p*histDnext 2 p=actualOrdinaryFstar S step row p:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  let F:=actualOrdinaryFstar S step row
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  have hB:=actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' γ3 hmin hκ hκs hσ hσ' C
  have hw:0<w:=hB.1
  have hwπ:w<Real.pi:=hB.2.1
  have hDom:=actualHistoryExteriorPhysicalBoxDomain432 w hw hwπ
  have hAnal:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) (actualHistoryComplexBox432 w):=by
    intro I J' p hp
    have h:=actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl p hp
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp h) I)) J'
  have hRs:∀q∈actualHistoryComplexBox432 w,(F (fun i=>-star (q i))).map star=F q ∧ (F (-q))ᵀ=F q:=
    fun q hq=>actualOldNativeFstarUniformRealitySharp432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl q hq
  have hCov:∀q∈actualHistoryComplexBox432 w,∀η:HistSignedCoord,
      (histCohomologicalAction 2 η q)⁻¹*F (histSignedMomentum η q)*histCohomologicalAction 2 η q=F q:=
    fun q hq η=>actualOldNativeFstarUniformSigned432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl q hq η
  exact actualHistC3LiteralFactor432 _ hDom F hAnal
    (fun q hq=>(hB.2.2.1 q hq).2) (fun q hq=>(hB.2.2.1 q hq).1)
    (fun q hq i=>by simpa using hq i)
    (actualOldNativeConjNegBox432 w) (fun q hq η=>actualOldNativeSignedMomentumBox432 η w q hq)
    (fun q hq=>(hRs q hq).1) (fun q hq=>(hRs q hq).2) hCov γ3 p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3UniformLiteralFactor432
