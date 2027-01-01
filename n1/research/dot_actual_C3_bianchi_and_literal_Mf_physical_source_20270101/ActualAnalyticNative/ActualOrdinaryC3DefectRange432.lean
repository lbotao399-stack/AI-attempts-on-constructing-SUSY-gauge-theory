import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualModifiedHistoryMetricRealPositive432
import ActualHistoryC3RangeLower432

/-! Literal actual Zstar lower and coarse response use only genuine
unmodified deficit, fine complement, and selected row budgets.
No assertion that the analytic bounds are already populated. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix ComplexOrder MatrixOrder BigOperators

theorem actualOrdinaryZstarCoarseLower432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(c:ℝ)
    (hZ:(actualOrdinaryUnmodifiedZ0432 S step p+
      (c:ℂ) • actualOrdinaryCoarseComplementGram432 S step p).PosSemidef)
    (hFine:(((row.σout-c-1:ℝ):ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
      (row.σfine:ℂ) • actualOrdinaryFineComplementGram432 S step p).PosSemidef):
    (actualOrdinaryZstar S step row p-actualOrdinaryCoarseComplementGram432 S step p).PosSemidef:=by
  have h:=hZ.add hFine
  rw [actualOrdinaryCorrectedZstarSplit432]
  convert h using 1
  ext i j
  simp [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem actualOrdinaryCoarseGramHermitian432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:∀i,(p i).im=0)
    (hH:((actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹).IsHermitian):
    actualOrdinaryCoarseComplementGram432 S step p=
      (actualOrdinaryCoarseComplement432 S step p)ᴴ*actualOrdinaryCoarseComplement432 S step p:=by
  unfold actualOrdinaryCoarseComplementGram432 actualOrdinaryCoarseComplement432
  rw [Matrix.conjTranspose_mul,hH,←actualHistDnextRealStar432 2 p hp]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem actualOrdinaryC3FstarRangeLower432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(p:HistMomentum)(hp:∀i,(p i).im=0)
    (hH:((actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹).IsHermitian)
    (hO:(actualModifiedH (actualOrdinaryPoleStep S step) row.σout p).IsHermitian)
    (hK:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p))
    (hZ:(actualOrdinaryZstar S step row p-
      actualOrdinaryCoarseComplementGram432 S step p).PosSemidef)
    (m:ℝ)
    (hR:let R:=1+(row.σout:ℂ) • (histDnext 2 p*
      (actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹*histDnextStar 2 p)
      ((1:Matrix HistThree HistThree ℂ)-(m:ℂ) • (Rᴴ*R)).PosSemidef):
    (actualOrdinaryFstar S step row p-(m:ℂ) • (histDnextStar 2 p*histDnext 2 p)).PosSemidef:=by
  let H:=actualModifiedH (actualOrdinaryPoleStep S step) row.σout p
  let A:=actualOrdinaryCoarseComplement432 S step p
  let R:Matrix HistThree HistThree ℂ:=1+(row.σout:ℂ) • (histDnext 2 p*
      (actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹*histDnextStar 2 p)
  let E:=histDnext 2 p
  have hstar:histDnextStar 2 p=Eᴴ:=actualHistDnextRealStar432 2 p hp
  have hRact:R*(A*H)=E:=actualOrdinaryComplementResponse432 S step row p hK
  have hZ1: (Hᴴ*(actualOrdinaryZstar S step row p-Aᴴ*A)*H).PosSemidef:=by
    rw [←actualOrdinaryCoarseGramHermitian432 S step p hp hH]
    exact hZ.conjTranspose_mul_mul_same H
  have hR1:((A*H)ᴴ*((1:Matrix HistThree HistThree ℂ)-(m:ℂ) • (Rᴴ*R))*(A*H)).PosSemidef:=
    hR.conjTranspose_mul_mul_same (A*H)
  have hZeq:Hᴴ*(actualOrdinaryZstar S step row p-Aᴴ*A)*H=
    actualOrdinaryFstar S step row p-(A*H)ᴴ*(A*H):=by
    unfold actualOrdinaryFstar
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.conjTranspose_mul]
    change Hᴴ*actualOrdinaryZstar S step row p*H-Hᴴ*(Aᴴ*A)*H=H*actualOrdinaryZstar S step row p*H-Hᴴ*Aᴴ*(A*H)
    rw [show Hᴴ=H from hO]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hReq:(A*H)ᴴ*((1:Matrix HistThree HistThree ℂ)-(m:ℂ) • (Rᴴ*R))*(A*H)=
    (A*H)ᴴ*(A*H)-(m:ℂ) • (Eᴴ*E):=by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,←hRact,Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hZeq] at hZ1
  rw [hReq] at hR1
  rw [hstar]
  convert hZ1.add hR1 using 1
  abel

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryZstarCoarseLower432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryC3FstarRangeLower432
