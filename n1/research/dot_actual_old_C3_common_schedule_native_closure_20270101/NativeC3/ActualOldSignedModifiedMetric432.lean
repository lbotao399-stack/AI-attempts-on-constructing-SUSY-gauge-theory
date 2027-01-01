import ActualOldSignedRegularMetric432
import ActualHistoryExteriorSignedSharp432
import ActualOrdinaryPositiveRowsSymbol432

/-! Actual modified metric signed covariance on precisely the true
invertible regular/modified matrices. Signed cochain action is the
same ordered physical basis and predecessor phase. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldMatrixInvIntertwine432 {I:Type}[Fintype I][DecidableEq I]
    (A B C:Matrix I I ℂ)(hA:IsUnit A)(hB:IsUnit B)(h:B*C=C*A):
    B⁻¹*C=C*A⁻¹:=by
  have ha:=Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hb:=Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  calc
    _=(B⁻¹*C)*(A*A⁻¹):=by rw [ha,Matrix.mul_one]
    _=B⁻¹*(C*A)*A⁻¹:=by simp only [Matrix.mul_assoc]
    _=B⁻¹*(B*C)*A⁻¹:=by rw [←h]
    _=((B⁻¹*B)*C)*A⁻¹:=by simp only [Matrix.mul_assoc]
    _=_:=by rw [hb,Matrix.one_mul]

theorem actualOldSignedDnextStarIntertwine432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    histDnextStar r (histSignedMomentum σ p)*histCohomologicalAction (r+1) σ p=
      histCohomologicalAction r σ p*histDnextStar r p:=by
  have h:=actualHistDnextStarSignedCovariance432 r σ p
  rw [actualHistCohomologicalInverse432,actualHistCohomologicalInverse432] at h
  have h1:=actualHistCohomologicalSharpMul432 r σ p
  have h1':histCohomologicalAction r σ p*(histCohomologicalAction r σ (-p))ᵀ=1:=
    mul_eq_one_comm.mp h1
  have h2:=actualHistCohomologicalSharpMul432 (r+1) σ p
  calc
    _=(histCohomologicalAction r σ p*(histCohomologicalAction r σ (-p))ᵀ)*
        (histDnextStar r (histSignedMomentum σ p)*histCohomologicalAction (r+1) σ p):=by
      rw [h1',Matrix.one_mul]
    _=histCohomologicalAction r σ p*((histCohomologicalAction r σ (-p))ᵀ*
        histDnextStar r (histSignedMomentum σ p))*histCohomologicalAction (r+1) σ p:=by
      simp only [Matrix.mul_assoc]
    _=histCohomologicalAction r σ p*(histDnextStar r p*(histCohomologicalAction (r+1) σ (-p))ᵀ)*
        histCohomologicalAction (r+1) σ p:=by rw [h]
    _=_:=by simp only [Matrix.mul_assoc,h2,Matrix.mul_one]

theorem actualOldSignedModifiedInv432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(s:ℝ)(p:HistMomentum)
    (hA:IsUnit (actualRegularHsymbol S p))(hB:IsUnit (actualRegularHsymbol S (histSignedMomentum σ p))):
    actualModifiedHinv S s (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualModifiedHinv S s p:=by
  let C:=histCohomologicalAction 2 σ p
  let C3:=histCohomologicalAction 3 σ p
  let A:=actualRegularHsymbol S p
  let B:=actualRegularHsymbol S (histSignedMomentum σ p)
  have hI:B⁻¹*C=C*A⁻¹:=actualOldMatrixInvIntertwine432 A B C hA hB (actualOldSignedRegularHMatrix432 S σ h p)
  have hE:=actualHistDnextSignedCovariance432 2 σ p
  have hEs:=actualOldSignedDnextStarIntertwine432 2 σ p
  have hprod:(B⁻¹*histDnextStar 2 (histSignedMomentum σ p)*histDnext 2 (histSignedMomentum σ p)*B⁻¹)*C=
    C*(A⁻¹*histDnextStar 2 p*histDnext 2 p*A⁻¹):=by
    calc
      _=B⁻¹*(histDnextStar 2 (histSignedMomentum σ p)*
        (histDnext 2 (histSignedMomentum σ p)*(B⁻¹*C))):=by simp only [Matrix.mul_assoc]
      _=B⁻¹*(histDnextStar 2 (histSignedMomentum σ p)*
        ((histDnext 2 (histSignedMomentum σ p)*C)*A⁻¹)):=by rw [hI,Matrix.mul_assoc]
      _=B⁻¹*(histDnextStar 2 (histSignedMomentum σ p)*((C3*histDnext 2 p)*A⁻¹)):=by rw [hE]
      _=B⁻¹*((histDnextStar 2 (histSignedMomentum σ p)*C3)*histDnext 2 p*A⁻¹):=by simp only [Matrix.mul_assoc]
      _=B⁻¹*((C*histDnextStar 2 p)*histDnext 2 p*A⁻¹):=by rw [hEs]
      _=(B⁻¹*C)*(histDnextStar 2 p*histDnext 2 p*A⁻¹):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hI];simp only [Matrix.mul_assoc]
  unfold actualModifiedHinv
  change (B⁻¹+(s:ℂ) • (B⁻¹*histDnextStar 2 (histSignedMomentum σ p)*
    histDnext 2 (histSignedMomentum σ p)*B⁻¹))*C=C*(A⁻¹+(s:ℂ) • (A⁻¹*histDnextStar 2 p*histDnext 2 p*A⁻¹))
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,hI,hprod]

theorem actualOldSignedModifiedH432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(s:ℝ)(p:HistMomentum)
    (hA:IsUnit (actualRegularHsymbol S p))(hB:IsUnit (actualRegularHsymbol S (histSignedMomentum σ p)))
    (hK:IsUnit (actualModifiedHinv S s p))(hK':IsUnit (actualModifiedHinv S s (histSignedMomentum σ p))):
    actualModifiedH S s (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualModifiedH S s p:=
  actualOldMatrixInvIntertwine432 _ _ _ hK hK' (actualOldSignedModifiedInv432 S σ h s p hA hB)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedModifiedH432
