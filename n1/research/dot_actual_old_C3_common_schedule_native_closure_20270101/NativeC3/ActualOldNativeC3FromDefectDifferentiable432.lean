import ActualOldNativeConjNegDifferentiableAt432
import ActualOldNativeFstarSignedComplexBox432
import ActualOldNativeRealSymComplexBox432
import ActualHistoryExteriorSignedSharp432

/-! Actual C3 complex differentiability on the same physical box.
Both source and output conjugation are combined; the other
averages are analytic signed monomial transport and sharp. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeCohomologicalInverseAnalytic432(r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    AnalyticAt ℂ (fun q=>(histCohomologicalAction r σ q)⁻¹) p:=by
  simp_rw [actualHistCohomologicalInverse432]
  apply analyticAt_pi_iff.mpr;intro I
  apply analyticAt_pi_iff.mpr;intro J
  exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
    (actualOldNativeCohomologicalActionAnalytic432 r σ (-p))) J)) I).comp
      (f:=fun q:HistMomentum=>-q) (g:=fun q=>histCohomologicalAction r σ q J I) analyticAt_id.neg

theorem actualOldNativeC3FromDefectDifferentiable432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)(w:ℝ)
    (hB:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 w))
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistFace 3):
    DifferentiableAt ℂ (fun q=>actualC3FromDefect F γ q a b) p:=by
  let B:=histDoubleBianchiLift F
  let R:=histOrdinaryRealSym B
  let H:=histHermitianSym R
  have hR(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w)(i j:HistFace 3):
      DifferentiableAt ℂ (fun r=>R r i j) q:=by
    have h1: DifferentiableAt ℂ (fun r=>B r i j) q:=(hB i j q hq).differentiableAt
    have h2: DifferentiableAt ℂ (fun r=>star (B (fun k=>-star (r k)) i j)) q:=
      actualOldNativeConjNegDifferentiableAt432 (fun r=>B r i j) q
        ((hB i j _ (actualOldNativeConjNegBox432 w q hq)).differentiableAt)
    exact (h1.add h2).const_mul _
  have hH(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w)(i j:HistFace 3):
      DifferentiableAt ℂ (fun r=>H r i j) q:=by
    have hNeg:(-q)∈actualHistoryComplexBox432 w:=by intro i;simpa using hq i
    have h2:DifferentiableAt ℂ (fun r=>R (-r) j i) q:=
      (hR (-q) hNeg j i).comp q differentiableAt_id.neg
    exact ((hR q hq i j).add h2).const_mul _
  unfold actualC3FromDefect histSignedSymmetricAverage
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  apply DifferentiableAt.add
  · apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro σ _
    simp only [Matrix.mul_apply]
    apply DifferentiableAt.fun_sum
    intro j _
    apply DifferentiableAt.mul
    · apply DifferentiableAt.fun_sum
      intro i _
      apply DifferentiableAt.mul
      · exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
          (actualOldNativeCohomologicalInverseAnalytic432 3 σ p)) a)) i).differentiableAt
      · exact (hH _ (actualOldNativeSignedMomentumBox432 σ w p hp) i j).comp p
          (actualOldNativeSignedMomentumAnalytic432 σ p).differentiableAt
    · exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualOldNativeCohomologicalActionAnalytic432 3 σ p)) j)) b).differentiableAt
  · exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistDnextStarAnalyticAt432 3 p)
        (actualHistDnextAnalyticAt432 3 p))) a)) b).differentiableAt.const_mul _

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3FromDefectDifferentiable432
