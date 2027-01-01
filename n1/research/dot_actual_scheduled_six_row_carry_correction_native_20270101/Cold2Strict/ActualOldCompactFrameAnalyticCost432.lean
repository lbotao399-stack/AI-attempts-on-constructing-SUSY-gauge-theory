import ActualOldOrderedCompactMinRootChord432
import ActualFramePairChordSquare432

/-! Literal original compact ordered physical totalCost equals
the actual analytic frameObjective on the genuine exp coordinates
with exact 1/(2|I|²) factor. No distinct objective fitted. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFrameExpGroupNegInv432(v:Fin 3→ℝ):
    actualFrameExpGroup (fun c=>-v c)=(actualFrameExpGroup v)⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (fun c=>-v c))=fundamental ((actualFrameExpGroup v)⁻¹)
  rw [fund_inv,actualFrameExpGroupMatrix,actualFrameExpGroupMatrix,actualFrameExpQuat,actualFrameExpQuat]
  have hs:(∑a:Fin 3,(-v a)^2)=∑a:Fin 3,v a^2:=by simp
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [quat,Matrix.star_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] <;> ring

variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldOrderedCompactAnalyticCost432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I):
    actualFrameObjective U (actualOrderedFrameTable r lift σ) 0 z=
      ((Fintype.card I:ℝ)^2)⁻¹*(1/2:ℝ)*
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
          (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c))):=by
  unfold actualFrameObjective totalCost pairCost
  rw [mul_assoc]
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  let W:=actualOrderedFrameTable r lift σ
  let g:=actualFrameFullPairGroup432 U W 0 z i j o
  have hg:g=actualFrameExpGroup (fun c=>z (i,c))*
      actualOldOrderedCompactBasedPair432 U W i j o*(actualFrameExpGroup (fun c=>z (j,c)))⁻¹:=by
    unfold g actualFrameFullPairGroup432 actualOldOrderedCompactBasedPair432
    rw [actualOldFrameExpGroupNegInv432]
  have hmatrix:fundamental g=actualFrameExp (fun c=>z (i,c))*actualFramePairMatrix U W 0 i j o*
      actualFrameExp (fun c=>-z (j,c)):=actualFrameFullPairGroupRead432 U W 0 z i j o
  change (1/24:ℝ)*(1-(1/2:ℝ)*traceReal (actualFrameExp (fun c=>z (i,c))*
      actualFramePairMatrix U W 0 i j o*actualFrameExp (fun c=>-z (j,c))))=
      (1/2:ℝ)*((1/24:ℝ)*chord (actualFrameExpGroup (fun c=>z (i,c))*
        actualOldOrderedCompactBasedPair432 U W i j o*(actualFrameExpGroup (fun c=>z (j,c)))⁻¹)^2)
  rw [←hmatrix,←hg]
  have hch:=chord_sq g
  have ht:=traceReal_eq g
  rw [ht]
  nlinarith [hch]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactAnalyticCost432
