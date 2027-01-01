import ActualOrdinaryC3DefectRange432
import ActualHistoryC3EntryBilinearBound432

/-! The analytic unmodified comparison is the literal same corrected
history Fstar with just sigma_f/sigma_out set to zero. This is a
comparison identity, not an alternate physical generated row. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder

def actualOrdinaryZeroSigmaRow432 (row:ActualOrdinaryRowConstants):ActualOrdinaryRowConstants:=
  {row with σfine:=0, σout:=0}

def actualOrdinaryFzero432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  let O:=actualOrdinaryPoleStep S step
  actualRegularHsymbol O p*actualOrdinaryUnmodifiedZ0432 S step p*actualRegularHsymbol O p

theorem actualOrdinaryZeroSigmaH432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hH:IsUnit (actualRegularHsymbol S p)):
    actualModifiedH S 0 p=actualRegularHsymbol S p:=by
  unfold actualModifiedH actualModifiedHinv
  simp only [Complex.ofReal_zero,zero_smul,add_zero]
  letI:=hH.invertible
  exact Matrix.inv_inv_of_invertible _

theorem actualOrdinaryZeroSigmaZ432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum):
    actualOrdinaryZstar S step (actualOrdinaryZeroSigmaRow432 row) p=
      actualOrdinaryUnmodifiedZ0432 S step p:=by
  rw [actualOrdinaryCorrectedZstarSplit432]
  simp [actualOrdinaryZeroSigmaRow432]

theorem actualOrdinaryZeroSigmaFstar432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hH:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p)):
    actualOrdinaryFstar S step (actualOrdinaryZeroSigmaRow432 row) p=
      actualOrdinaryFzero432 S step p:=by
  unfold actualOrdinaryFstar actualOrdinaryFzero432
  rw [actualOrdinaryZeroSigmaZ432]
  change actualModifiedH (actualOrdinaryPoleStep S step) 0 p*
    actualOrdinaryUnmodifiedZ0432 S step p*actualModifiedH (actualOrdinaryPoleStep S step) 0 p=_
  rw [actualOrdinaryZeroSigmaH432 _ _ hH]

/-- The actual unmodified deficit is bounded below by the same coarse
complement Gram from any true real bound on its literal Bianchi factor.
The supplied PSD on the three-form factor is obtained from the actual
entry cap (not from fitted roots). -/
theorem actualOrdinaryUnmodifiedZCoarseLower432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(c:ℝ)
    (B:Matrix HistThree HistThree ℂ)
    (hH:(actualRegularHsymbol (actualOrdinaryPoleStep S step) p).IsHermitian)
    (hHu:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hp:∀i,(p i).im=0)
    (hF:histDnextStar 2 p*B*histDnext 2 p=actualOrdinaryFzero432 S step p)
    (hB:(B+(c:ℂ) • (1:Matrix HistThree HistThree ℂ)).PosSemidef):
    (actualOrdinaryUnmodifiedZ0432 S step p+
      (c:ℂ) • actualOrdinaryCoarseComplementGram432 S step p).PosSemidef:=by
  let H:=actualRegularHsymbol (actualOrdinaryPoleStep S step) p
  let A:=actualOrdinaryCoarseComplement432 S step p
  let E:=histDnext 2 p
  have hstar:histDnextStar 2 p=Eᴴ:=actualHistDnextRealStar432 2 p hp
  have hi:(H⁻¹).IsHermitian:=hH.inv
  have hA:A=E*H⁻¹:=rfl
  have hG:actualOrdinaryCoarseComplementGram432 S step p=Aᴴ*A:=
    actualOrdinaryCoarseGramHermitian432 S step p hp hi
  have hZ:Aᴴ*B*A=actualOrdinaryUnmodifiedZ0432 S step p:=by
    rw [hA,Matrix.conjTranspose_mul,hi]
    rw [hstar] at hF
    change Eᴴ*B*E=H*actualOrdinaryUnmodifiedZ0432 S step p*H at hF
    calc
      _=H⁻¹*(Eᴴ*B*E)*H⁻¹:=by simp only [Matrix.mul_assoc]
      _=H⁻¹*(H*actualOrdinaryUnmodifiedZ0432 S step p*H)*H⁻¹:=by rw [hF]
      _=(H⁻¹*H)*actualOrdinaryUnmodifiedZ0432 S step p*(H*H⁻¹):=by simp only [Matrix.mul_assoc]
      _=_:=by
        have h:=((Matrix.isUnit_iff_isUnit_det _).mp hHu)
        rw [Matrix.nonsing_inv_mul _ h,Matrix.mul_nonsing_inv _ h,Matrix.one_mul,Matrix.mul_one]
  have hh:=hB.conjTranspose_mul_mul_same A
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hZ,←hG] at hh
  exact hh

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryZeroSigmaFstar432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryUnmodifiedZCoarseLower432
