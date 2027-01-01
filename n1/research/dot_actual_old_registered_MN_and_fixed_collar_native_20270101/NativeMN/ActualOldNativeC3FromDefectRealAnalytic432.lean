import ActualOldNativeC3FromDefectDifferentiable432
import Mathlib.Analysis.Analytic.Constructions

/-! Same C3 is also real-analytic: the two conjugations are
actual continuous real-linear maps. This provides continuous first
derivative after complex differentiability has separately been
proved, without asserting a generic multivariable identity theorem. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
theorem actualOldNativeC3FromDefectRealAnalytic432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)(γ:ℝ)(w:ℝ)
    (hB:∀I J,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I J) (actualHistoryComplexBox432 w))
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(a b:HistFace 3):
    AnalyticAt ℝ (fun q=>actualC3FromDefect F γ q a b) p:=by
  let B:=histDoubleBianchiLift F
  let R:=histOrdinaryRealSym B
  let H:=histHermitianSym R
  have hR(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w)(i j:HistFace 3):
      AnalyticAt ℝ (fun r=>R r i j) q:=by
    have h1: AnalyticAt ℝ (fun r=>B r i j) q:=(hB i j q hq).restrictScalars
    have h2: AnalyticAt ℝ (fun r=>star (B (fun k=>-star (r k)) i j)) q:=
      by
        let N:=actualOldNativeMomentumConjNegCLM432
        have hN:AnalyticAt ℝ N q:=N.analyticAt q
        have hC:AnalyticAt ℝ Complex.conjCLE.toContinuousLinearMap (B (N q) i j):=
          Complex.conjCLE.toContinuousLinearMap.analyticAt _
        have hNbox:N q∈actualHistoryComplexBox432 w:=by
          rw [show N q=(fun k=>-star (q k)) from actualOldNativeMomentumConjNegApply432 q]
          exact actualOldNativeConjNegBox432 w q hq
        have hBreal:AnalyticAt ℝ (fun p=>B p i j) (N q):=(hB i j (N q) hNbox).restrictScalars
        have hComp:AnalyticAt ℝ (fun r=>Complex.conjCLE.toContinuousLinearMap (B (N r) i j)) q:=AnalyticAt.comp (f:=fun r=>B (N r) i j) (g:=fun z:ℂ=>Complex.conjCLE.toContinuousLinearMap z) hC (hBreal.comp hN)
        change AnalyticAt ℝ (fun r=>star (B (N r) i j)) q at hComp
        simpa only [N,actualOldNativeMomentumConjNegApply432] using hComp
    exact analyticAt_const.mul (h1.add h2)
  have hH(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 w)(i j:HistFace 3):
      AnalyticAt ℝ (fun r=>H r i j) q:=by
    have hNeg:(-q)∈actualHistoryComplexBox432 w:=by intro i;simpa using hq i
    have h2:AnalyticAt ℝ (fun r=>R (-r) j i) q:=
      (hR (-q) hNeg j i).comp analyticAt_id.neg
    exact analyticAt_const.mul ((hR q hq i j).add h2)
  unfold actualC3FromDefect histSignedSymmetricAverage
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  apply AnalyticAt.add
  · apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro σ _
    simp only [Matrix.mul_apply]
    apply Finset.analyticAt_fun_sum
    intro j _
    apply AnalyticAt.mul
    · apply Finset.analyticAt_fun_sum
      intro i _
      apply AnalyticAt.mul
      · exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
          (actualOldNativeCohomologicalInverseAnalytic432 3 σ p)) a)) i).restrictScalars
      · exact (hH _ (actualOldNativeSignedMomentumBox432 σ w p hp) i j).comp
          ((actualOldNativeSignedMomentumAnalytic432 σ p).restrictScalars)
    · exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualOldNativeCohomologicalActionAnalytic432 3 σ p)) j)) b).restrictScalars
  · apply AnalyticAt.mul analyticAt_const
    exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
      (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistDnextStarAnalyticAt432 3 p)
        (actualHistDnextAnalyticAt432 3 p))) a)) b).restrictScalars

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3FromDefectRealAnalytic432
