import ActualOrdinaryUnmodifiedDefect432
import ActualHistoryC3HermitianReal432

/-! Actual finite entry cap bounds both signs of the literal C3
quadratic form; zero-sigma unmodified deficit then has exact
relative coarse lower with no independent F0 source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder

theorem actualHistVecEntryShiftPSD432 {I:Type}[Fintype I][DecidableEq I]
    (B:Matrix I I ℂ)(hB:B.IsHermitian)(C:ℝ)(hc:0≤C)(hEntry:∀i j,‖B i j‖≤C):
    (B+(((Fintype.card I:ℝ)*C):ℂ) • (1:Matrix I I ℂ)).PosSemidef:=by
  let c:ℝ:=(Fintype.card I:ℝ)*C
  have h:=actualHistVecQuadPSD432 B (-c) hB (by
    intro z
    have hb:=actualHistVecBilinearEntryCap432 B C hc hEntry z z
    have hz:0≤actualHistVecNormSq432 z:=actualHistVecNormSqNonneg432 z
    change ‖actualHistVecPair432 z (B*ᵥz)‖≤c*Real.sqrt (actualHistVecNormSq432 z)*Real.sqrt (actualHistVecNormSq432 z) at hb
    rw [mul_assoc,Real.mul_self_sqrt hz] at hb
    unfold actualHistVecQuad432
    linarith [neg_abs_le (actualHistVecPair432 z (B*ᵥz)).re,Complex.abs_re_le_norm (actualHistVecPair432 z (B*ᵥz))])
  simpa [c,sub_eq_add_neg] using h

theorem actualOrdinaryUnmodifiedRelativeEntryLower432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(hp:∀i,(p i).im=0)
    (hH:(actualRegularHsymbol (actualOrdinaryPoleStep S step) p).IsHermitian)
    (hHu:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hF:histDnextStar 2 p*
      actualC3FromDefect (actualOrdinaryFstar S step (actualOrdinaryZeroSigmaRow432 row)) 0 p*
      histDnext 2 p=actualOrdinaryFstar S step (actualOrdinaryZeroSigmaRow432 row) p)
    (C:ℝ)(hc:0≤C)
    (hEntry:∀i j,‖actualC3FromDefect (actualOrdinaryFstar S step (actualOrdinaryZeroSigmaRow432 row)) 0 p i j‖≤C):
    (actualOrdinaryUnmodifiedZ0432 S step p+
      (((Fintype.card HistThree:ℝ)*C):ℂ) • actualOrdinaryCoarseComplementGram432 S step p).PosSemidef:=by
  let F:=actualOrdinaryFstar S step (actualOrdinaryZeroSigmaRow432 row)
  let B:=actualC3FromDefect F 0 p
  have hb:=actualHistVecEntryShiftPSD432 B (actualHistC3HermitianReal432 F 0 p hp) C hc hEntry
  have hf:histDnextStar 2 p*B*histDnext 2 p=actualOrdinaryFzero432 S step p:=by
    rw [←actualOrdinaryZeroSigmaFstar432 S step row p hHu]
    exact hF
  simpa only [Complex.ofReal_mul] using (actualOrdinaryUnmodifiedZCoarseLower432 S step p ((Fintype.card HistThree:ℝ)*C) B hH hHu hp hf (by simpa only [Complex.ofReal_mul] using hb))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryUnmodifiedRelativeEntryLower432
