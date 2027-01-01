import ActualOldUniformJGram432
import ActualOldCorrectedTMetricCountingUnified432
import ActualHistoryCurvatureRankOne432

/-! The actual old direct J row Gram on literal physical exact
curvatures equals the actual old K Hessian. The auxiliary σ
term disappears by the exact d2d1 cochain identity, not an estimate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder
theorem rawTopNativeD1RealStar432(p:HistMomentum)(hr:∀i,(p i).im=0):
    histD1star p=(histD1 p)ᴴ:=by
  ext i I
  unfold histD1star histD1
  simp only [Matrix.transpose_apply,Matrix.conjTranspose_apply,star_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:I.val.erase a={i}
  · rw [if_pos ha,if_pos ha,star_mul,star_pow,star_neg,star_one]
    rw [←actualHistQStarReal432 p hr a]
    exact mul_comm _ _
  · simp [ha]

theorem rawTopNativeOldJCurvatureGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (p:HistMomentum)(hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    let S:=actualOldDiagonalHistory432 steps
    let U:=actualJSymbol S row.σfine row.cdfine row.fineRoot p*histD1 p
    Uᴴ*U=actualHistCurvatureK432 S p:=by
  intro S U
  have hpR:=actualHistoryRealCompactInsideCube432 _ hp
  have hL:∀s∈steps,1<s.L:=fun s hs=>by
    have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1
    omega
  have hκ':∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hH:IsUnit (actualRegularHsymbol S p):=(actualOldDiagonalHistoryHPosDefReal432 steps hL hκ' p hpR).isUnit
  have hK:IsUnit (actualModifiedHinv S row.σfine p):=(actualOldModifiedHistoryHinvPosDefReal432 steps hL hκ'
    row.σfine hRow.σnonneg p hpR).isUnit
  have hj:=actualOldUniformJGram432 J steps hA hJ κmin hmin hκ row hRow p hp
  let A:=actualJSymbol S row.σfine row.cdfine row.fineRoot p
  let D:=histD1 p
  have ha:Aᴴ*A=actualModifiedH S row.σfine p:=hj
  change (A*D)ᴴ*(A*D)=actualHistCurvatureK432 S p
  calc
    _=Dᴴ*((Aᴴ*A)*D):=by rw [Matrix.conjTranspose_mul];simp only [Matrix.mul_assoc]
    _=Dᴴ*(actualModifiedH S row.σfine p*D):=by rw [ha]
    _=Dᴴ*(actualRegularHsymbol S p*D):=by rw [actualHistoryModifiedH_d1_432 S row.σfine p hH hK]
    _=_:=by unfold D actualHistCurvatureK432; rw [rawTopNativeD1RealStar432 p (fun i=>(hpR i).1),Matrix.mul_assoc]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeD1RealStar432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeOldJCurvatureGram432
