import ActualOldFineComplementKillsExact432
import ActualOldTwoFaceHodgeIdentity432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldFineComplementHodgeFactor432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hT:ActualOrdinaryCorrectedTTransferAt432 S step p)
    (hH:IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hO:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hq:histQ p≠0):
    let F:=actualOrdinaryFineComplement432 S step p l
    let H:=actualRegularHsymbol (actualOrdinaryPoleStep S step) p
    F=((actualHistQNormSq432 p:ℂ)⁻¹) •
      (F*H*(histDnext 2 p)ᴴ*actualOrdinaryCoarseComplement432 S step p):=by
  let F:=actualOrdinaryFineComplement432 S step p l
  let H:=actualRegularHsymbol (actualOrdinaryPoleStep S step) p
  let D:=histD1 p
  let E:=histDnext 2 p
  let s:ℂ:=actualHistQNormSq432 p
  have hs:s≠0:=by dsimp [s]; exact_mod_cast (actualHistQNormSqPositive432 p hq).ne'
  have hI:H*H⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hO)
  have hD:F*(H*D)=0:=actualOldFineComplementKillsExact432 S step p l hT hH
  have hK:D*Dᴴ+Eᴴ*E=s • (1:Matrix HistTwo HistTwo ℂ):=actualOldTwoFaceHodgeIdentity432 p
  have he:F*H*(Eᴴ*E)=s • (F*H):=by
    calc
      _=F*H*(D*Dᴴ+Eᴴ*E):=by
        rw [Matrix.mul_add,←Matrix.mul_assoc (F*H) D Dᴴ,Matrix.mul_assoc F H D,hD,Matrix.zero_mul,zero_add]
      _=_:=by rw [hK,Matrix.mul_smul,Matrix.mul_one]
  change F=s⁻¹ • (F*H*Eᴴ*(E*H⁻¹))
  calc
    F=F*(H*H⁻¹):=by rw [hI,Matrix.mul_one]
    _=s⁻¹ • ((s • (F*H))*H⁻¹):=by
      rw [Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hs,one_smul,Matrix.mul_assoc]
    _=s⁻¹ • ((F*H*(Eᴴ*E))*H⁻¹):=by rw [he]
    _=_:=by simp only [Matrix.mul_assoc]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementHodgeFactor432
