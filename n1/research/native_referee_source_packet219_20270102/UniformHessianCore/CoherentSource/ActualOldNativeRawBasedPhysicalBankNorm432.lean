import ActualOldNativeRawBasedHessianAmbientCore432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldCompactFundEntryFromChord432(u:SU2)(i j:Fin 2):
    ‖fundamental u i j-(1:Mat2) i j‖≤chord u:=by
  have hu:=physicalUnitNorm u
  have hc:=chord_sq u
  have h1:‖fundamental u 0 0-1‖≤chord u:=by
    have hs:‖fundamental u 0 0-1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [Complex.sub_re,Complex.sub_im]
      nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have h2:‖fundamental u 0 1‖≤chord u:=by
    have hs:‖fundamental u 0 1‖^2≤chord u^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      nlinarith [sq_nonneg ((fundamental u 0 0).re-1),sq_nonneg (fundamental u 0 0).im]
    simpa only [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq hs (Real.sqrt_nonneg _)
  have hf:=fundamental_form u
  fin_cases i <;> fin_cases j
  · simpa using h1
  · simpa using h2
  · change ‖fundamental u 1 0-(1:Mat2) 1 0‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 0) hf
    rw [show fundamental u 1 0= -star (fundamental u 0 1) from h3]
    simpa using h2
  · change ‖fundamental u 1 1-(1:Mat2) 1 1‖≤chord u
    have h3:=congrArg (fun A:Mat2=>A 1 1) hf
    rw [show fundamental u 1 1= star (fundamental u 0 0) from h3]
    rw [show (1:Mat2) 1 1=1 by simp]
    change ‖(starRingEnd ℂ) (fundamental u 0 0)-1‖≤chord u
    have hh:=Complex.norm_conj (fundamental u 0 0-1)
    simp only [map_sub,map_one] at hh
    exact hh.trans_le h1

variable {n:ℕ}[NeZero n]
theorem actualOldBasedPhysicalPairEntry432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    fundamental (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)=
      actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o:=by
  unfold actualOldOrderedCompactBasedPair432 actualFramePairMatrix
  simp only [fund_mul,actualFramePathGroupRead432]

theorem actualOldBasedPhysicalBankNorm432(U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀x u o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) x u o)≤ε):
    ‖(fun x u o i j=>actualFramePairMatrix U (actualOrderedFrameTable r lift σ) 0 x u o i j)-
      actualOldBasedFlatBank432 (I:=I)‖≤ε:=by
  simp only [pi_norm_le_iff_of_nonneg hε,Pi.sub_apply,actualOldBasedFlatBank432]
  intro x u o i j
  rw [←actualOldBasedPhysicalPairEntry432]
  exact (actualOldCompactFundEntryFromChord432 _ i j).trans (hW x u o)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBasedPhysicalBankNorm432
