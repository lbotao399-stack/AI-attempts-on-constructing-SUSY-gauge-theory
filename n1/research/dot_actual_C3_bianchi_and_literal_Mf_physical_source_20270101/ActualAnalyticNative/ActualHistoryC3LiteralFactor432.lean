import ActualHistoryBianchiMatrixLift432
import ActualHistoryC3SymmetricFactor432

/-! Exact literal actual C3 factorization. All projections act on
the actual same double lift of the original doubly closed F.
Physical source covariance and actual admitted domain are explicit;
no free preimage and no positive complement claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix

theorem actualHistC3LiteralFactor432 (D:Set HistMomentum)
    (hDom:ActualHistLiftLocalDomain432 D)
    (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (hF:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) D)
    (hl:∀p∈D,histD1star p*F p=0)
    (hr:∀p∈D,F p*histD1 p=0)
    (hNeg:∀p∈D,-p∈D)
    (hRealDom:∀p∈D,(fun i=>-star (p i))∈D)
    (hSignedDom:∀p∈D,∀σ:HistSignedCoord,histSignedMomentum σ p∈D)
    (hReal:∀p∈D,(F (fun i=>-star (p i))).map star=F p)
    (hSharp:∀p∈D,(F (-p))ᵀ=F p)
    (hCov:∀p∈D,∀σ:HistSignedCoord,
      (histCohomologicalAction 2 σ p)⁻¹*F (histSignedMomentum σ p)*
        histCohomologicalAction 2 σ p=F p)
    (γ:ℝ)(p:HistMomentum)(hp:p∈D):
    histDnextStar 2 p*actualC3FromDefect F γ p*histDnext 2 p=F p:=by
  let B:=histDoubleBianchiLift F
  have hB:∀q∈D,histDnextStar 2 q*B q*histDnext 2 q=F q:=
    (actualHistDoubleBianchiMatrix432 D hDom F hF hl hr).2
  have hR:∀q∈D,histDnextStar 2 q*histOrdinaryRealSym B q*histDnext 2 q=F q:=by
    intro q hq
    exact actualHistOrdinaryRealSymFactor432 F B q (hB q hq)
      (hB _ (hRealDom q hq)) (hReal q hq)
  have hH:∀q∈D,histDnextStar 2 q*histHermitianSym (histOrdinaryRealSym B) q*histDnext 2 q=F q:=by
    intro q hq
    exact actualHistHermitianSymFactor432 F (histOrdinaryRealSym B) q
      (hR q hq) (hR (-q) (hNeg q hq)) (hSharp q hq)
  have hS:=actualHistSignedAverageFactor432 F
    (histHermitianSym (histOrdinaryRealSym B)) D p hp (hSignedDom p hp) hH (hCov p hp)
  change histDnextStar 2 p*(histSignedSymmetricAverage 3 (histHermitianSym (histOrdinaryRealSym B)) p+
    (γ:ℂ) • (histDnextStar 3 p*histDnext 3 p))*histDnext 2 p=F p
  rw [Matrix.mul_add,Matrix.add_mul,hS,actualHistGammaThreeFactorZero432,add_zero]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3LiteralFactor432
