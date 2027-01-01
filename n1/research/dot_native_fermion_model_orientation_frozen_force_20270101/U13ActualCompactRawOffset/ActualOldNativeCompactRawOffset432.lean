import ActualOldNativeRawSelectedPredictorMeanL1432
import ActualOldNativeScheduledRegisteredPullBounds432
import ActualOldNativeInputCarryBoundedDefect432
/-! The actual compact original input D fine/noise rows have a
global O(1) bound at fixed stage. Together with actual pull bounds
this pays the raw affine offset before the frozen fold, without
assuming weak local fields or replacing any raw predictor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualPhysicalRowsBuild851
open scoped BigOperators Matrix
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq C]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCompactFineRowAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (E:ℝ)(hE:0≤E)(hRow:∀q:F×Fin 3,∑p:F×Fin 3,|X.ell q p|≤E)
    (p:FC F):|X.eval.fine p|≤2*(Real.sqrt X.cd+E):=by
  have hK(q:F×Fin 3):|faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2|≤2:=
    (curvatureAbs _ _).trans (actualOldNativeCompactChordLeTwo432 _)
  change |(if p.2.1=0 then Real.sqrt X.cd*faceK X.U (X.fx p.1) (X.fμ p.1) (X.fν p.1) p.2.2
    else (X.ell*ᵥ(fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2)) (p.1,p.2.2))|≤_
  by_cases h:p.2.1=0
  · rw [if_pos h,abs_mul,abs_of_nonneg (Real.sqrt_nonneg X.cd)]
    have hh:=mul_le_mul_of_nonneg_left (hK (p.1,p.2.2)) (Real.sqrt_nonneg X.cd)
    linarith
  · rw [if_neg h]
    have hh:=actualOldNativeMatrixAbsoluteRowBound432 X.ell
      (fun q:F×Fin 3=>faceK X.U (X.fx q.1) (X.fμ q.1) (X.fν q.1) q.2) 2 E
      (by norm_num) hK (p.1,p.2.2) (hRow (p.1,p.2.2))
    exact hh.trans (by linarith [Real.sqrt_nonneg X.cd])
theorem actualOldNativeCompactNoiseRowAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(p:BC B):
    |X.eval.noise p|≤2*Real.sqrt X.κ:=by
  change |Real.sqrt X.κ*curvature (X.noiseGroup p.1) p.2|≤_
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh:=mul_le_mul_of_nonneg_left
    ((curvatureAbs (X.noiseGroup p.1) p.2).trans (actualOldNativeCompactChordLeTwo432 _)) (Real.sqrt_nonneg X.κ)
  linarith
theorem actualOldNativeCompactRawOffsetAbs432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (E PF PN:ℝ)(hE:0≤E)(hRow:∀q:F×Fin 3,∑p:F×Fin 3,|X.ell q p|≤E)
    (hPF:∀p:FC F,|pull X.eval (.inl p)|≤PF)
    (hPN:∀p:BC B,|pull X.eval (.inr p)|≤PN):
    (∀p:FC F,|X.eval.fine p-pull X.eval (.inl p)|≤2*(Real.sqrt X.cd+E)+PF)∧
    (∀p:BC B,|X.eval.noise p-pull X.eval (.inr p)|≤2*Real.sqrt X.κ+PN):=by
  exact ⟨fun p=>(abs_sub _ _).trans (add_le_add (actualOldNativeCompactFineRowAbs432 X E hE hRow p) (hPF p)),
    fun p=>(abs_sub _ _).trans (add_le_add (actualOldNativeCompactNoiseRowAbs432 X p) (hPN p))⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactFineRowAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactNoiseRowAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompactRawOffsetAbs432
