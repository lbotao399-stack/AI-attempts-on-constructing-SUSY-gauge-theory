import ActualHistoryExteriorSignedSharp432
import ActualHistorySignedCoordinateMetric432
import ActualOrdinaryPositiveRowsSymbol432

/-! Connect the exact original signed coordinate split convention
(target→source and Bool true positive) to the literal exterior
action convention (source→target, Bool true negative). No changed
history samples. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistExteriorToSplitSign432 (σ:HistSignedCoord):ActualHistorySignedCoordinate432:=
  (σ.1.symm,fun j=> !(σ.2 (σ.1.symm j)))

theorem actualHistExteriorSignedMomentumRebind432 (σ:HistSignedCoord)(p:HistMomentum):
    actualHistorySignedMomentum432 (actualHistExteriorToSplitSign432 σ) p=histSignedMomentum σ p:=by
  funext j
  unfold actualHistorySignedMomentum432 actualHistExteriorToSplitSign432 histSignedMomentum histAxisSign
  dsimp
  by_cases h:σ.2 (σ.1.symm j) <;> simp [h]

theorem actualHistExteriorSignedFaceRebind432 (σ:HistSignedCoord)(I:HistFace 2):
    actualHistorySignedFace432 (actualHistExteriorToSplitSign432 σ)
      (actualHistFaceImage432 2 σ.1 I)=I:=by
  apply Subtype.ext
  ext i
  simp [actualHistorySignedFace432,actualHistExteriorToSplitSign432,actualHistFaceImage432]

theorem actualHistSignedDiagonalIntertwine432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (f g:HistFace r→ℂ)(h:∀I,g (actualHistFaceImage432 r σ.1 I)=f I):
    Matrix.diagonal g*histCohomologicalAction r σ p=
      histCohomologicalAction r σ p*Matrix.diagonal f:=by
  ext J I
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,actualHistCohomologicalActionEntry432]
  by_cases he:J=actualHistFaceImage432 r σ.1 I
  · rw [he,h]
    simp only [if_pos rfl]
    ring
  · simp [he]

theorem actualHistRegularMetricSigned432 (S:ActualDiagonalPoleSplit)
    (σ:HistSignedCoord)(p:HistMomentum)
    (hS:ActualHistorySignedSplit432 S (actualHistExteriorToSplitSign432 σ)):
    actualRegularHsymbol S (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualRegularHsymbol S p:=by
  unfold actualRegularHsymbol
  apply actualHistSignedDiagonalIntertwine432
  intro I
  rw [←actualHistExteriorSignedMomentumRebind432,actualHistorySignedHentry432 S _ hS,
    actualHistExteriorSignedFaceRebind432]

theorem actualHistRegularMetricInverseSigned432 (S:ActualDiagonalPoleSplit)
    (σ:HistSignedCoord)(p:HistMomentum)
    (hS:ActualHistorySignedSplit432 S (actualHistExteriorToSplitSign432 σ))
    (hp:IsUnit (actualRegularHsymbol S p))
    (hq:IsUnit (actualRegularHsymbol S (histSignedMomentum σ p))):
    (actualRegularHsymbol S (histSignedMomentum σ p))⁻¹*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*(actualRegularHsymbol S p)⁻¹:=by
  let H:=actualRegularHsymbol S p
  let H':=actualRegularHsymbol S (histSignedMomentum σ p)
  let A:=histCohomologicalAction 2 σ p
  have h:H'*A=A*H:=actualHistRegularMetricSigned432 S σ p hS
  have hd:= (Matrix.isUnit_iff_isUnit_det _).mp hp
  have hd':= (Matrix.isUnit_iff_isUnit_det _).mp hq
  change H'⁻¹*A=A*H⁻¹
  calc
    _=(H'⁻¹*A)*(H*H⁻¹):=by rw [Matrix.mul_nonsing_inv _ hd,Matrix.mul_one]
    _=H'⁻¹*(A*H)*H⁻¹:=by noncomm_ring
    _=H'⁻¹*(H'*A)*H⁻¹:=by rw [h]
    _=(H'⁻¹*H')*A*H⁻¹:=by noncomm_ring
    _=A*H⁻¹:=by rw [Matrix.nonsing_inv_mul _ hd',Matrix.one_mul]

theorem actualHistModifiedMetricInvSigned432 (S:ActualDiagonalPoleSplit)
    (σ:HistSignedCoord)(p:HistMomentum)(c:ℝ)
    (hS:ActualHistorySignedSplit432 S (actualHistExteriorToSplitSign432 σ))
    (hp:IsUnit (actualRegularHsymbol S p))
    (hq:IsUnit (actualRegularHsymbol S (histSignedMomentum σ p))):
    actualModifiedHinv S c (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualModifiedHinv S c p:=by
  let H:=(actualRegularHsymbol S p)⁻¹
  let H':=(actualRegularHsymbol S (histSignedMomentum σ p))⁻¹
  let A:=histCohomologicalAction 2 σ p
  let C:=histCohomologicalAction 3 σ p
  have h:H'*A=A*H:=actualHistRegularMetricInverseSigned432 S σ p hS hp hq
  have hD:histDnext 2 (histSignedMomentum σ p)*A=C*histDnext 2 p:=
    actualHistDnextSignedCovariance432 2 σ p
  have hDs:histDnextStar 2 (histSignedMomentum σ p)*C=A*histDnextStar 2 p:=by
    have h0:=actualHistDnextStarSignedCovariance432 2 σ p
    have huA:IsUnit A:=by
      rw [←Matrix.isUnit_iff_isUnit_det]
      have hh:=actualHistCohomologicalSharpMul432 2 σ p
      have hd:=congrArg Matrix.det hh
      rw [Matrix.det_mul,Matrix.det_one] at hd
      exact isUnit_of_mul_eq_one_left _ hd
    have huC:IsUnit C:=by
      rw [←Matrix.isUnit_iff_isUnit_det]
      have hh:=actualHistCohomologicalSharpMul432 3 σ p
      have hd:=congrArg Matrix.det hh
      rw [Matrix.det_mul,Matrix.det_one] at hd
      exact isUnit_of_mul_eq_one_left _ hd
    have hA: A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huA)
    have hC:C⁻¹*C=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huC)
    calc
      _=(A*A⁻¹)*histDnextStar 2 (histSignedMomentum σ p)*C:=by rw [hA,Matrix.one_mul]
      _=A*(A⁻¹*histDnextStar 2 (histSignedMomentum σ p))*C:=by noncomm_ring
      _=A*(histDnextStar 2 p*C⁻¹)*C:=by rw [h0]
      _=A*histDnextStar 2 p*(C⁻¹*C):=by noncomm_ring
      _=_:=by rw [hC,Matrix.mul_one]
  unfold actualModifiedHinv
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
  rw [h]
  congr 1
  calc
    _=H'*histDnextStar 2 (histSignedMomentum σ p)*
      (histDnext 2 (histSignedMomentum σ p)*(H'*A)):=by noncomm_ring
    _=H'*histDnextStar 2 (histSignedMomentum σ p)*
      ((histDnext 2 (histSignedMomentum σ p)*A)*H):=by rw [h]; noncomm_ring
    _=H'*(histDnextStar 2 (histSignedMomentum σ p)*C)*histDnext 2 p*H:=by rw [hD]; noncomm_ring
    _=A*((H*histDnextStar 2 p)*histDnext 2 p*H):=by rw [hDs]; rw [←Matrix.mul_assoc H' A]; rw [h]; noncomm_ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistModifiedMetricInvSigned432
