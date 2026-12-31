import Step05ActualFirstProtectedConnectorGroupRoster432
import OriginalActualFrameQuaternionCenter851
import ActualFirstAllChannelMeasuredAffineTable432
import ActualOccupiedHeldPhysicalRepairPair432

/-! Actual protected quaternion predictor normalization yields the
literal SU2 group mean on the genuine nonzero branch, via actual
ordered group roster. No independent hUnit witness is fitted.
Native scripts not replayed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualFrameRowMinimizer851
open Step17Source.Occupied.Reindex
open scoped BigOperators Matrix

def actualFirstQuatMatrix432 (z:QSpace):Mat2:=quat (z 0) (z 1) (z 2) (z 3)

def actualFirstQuatLinear432:QSpace→ₗ[ℝ]Mat2 where
  toFun:=actualFirstQuatMatrix432
  map_add' x y:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [actualFirstQuatMatrix432,quat] <;> ring
  map_smul' r z:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [actualFirstQuatMatrix432,quat,Matrix.smul_apply] <;> ring

theorem actualFirstQuatLinearFund432 (u:SU2):
    actualFirstQuatLinear432 (qvec u)=fundamental u:=(fundamentalQuat u).symm

theorem actualFirstQuatMatrixRadius432 (z:QSpace):
    ((Matrix.trace (star (actualFirstQuatMatrix432 z)*actualFirstQuatMatrix432 z)).re/2)=‖z‖^2:=by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  simp [actualFirstQuatMatrix432,quat,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

variable {D:Type}[Fintype D]

theorem actualFirstGroupMeanMatrix432 (X:D→SU2)(w:D→ℝ):
    actualFirstQuatMatrix432 (actualAvg X w)=∑d,(w d:ℂ) • fundamental (X d):=by
  change actualFirstQuatLinear432 (actualAvg X w)=_
  unfold actualAvg
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul,actualFirstQuatLinearFund432]
  rfl

theorem actualFirstProtectedNormalizedGroupMatrix432 (X:D→SU2)(w:D→ℝ)
    (hz:actualAvg X w≠0):
    actualFirstProtectedNormalizedMean432 (∑d,(w d:ℂ) • fundamental (X d))=
      fundamental (normalizedGroup (actualAvg X w) hz):=by
  let z:=actualAvg X w
  rw [←actualFirstGroupMeanMatrix432]
  unfold actualFirstProtectedNormalizedMean432
  rw [actualFirstQuatMatrixRadius432,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [fundamentalQuat,normalizedGroupRead]
  change ((‖z‖:ℝ):ℂ)⁻¹ • actualFirstQuatLinear432 z=
    actualFirstQuatLinear432 (‖z‖⁻¹ • z)
  rw [map_smul]
  push_cast
  rfl

/-- Exact genuine normalized predictor group source. Successful
nonzero denominator is the original physical measured branch;
no assertion that all gauge configurations satisfy it. -/
theorem actualFirstProtectedNormalizedGroupWitness432 (X:D→SU2)(w:D→ℝ)
    (hz:actualAvg X w≠0):
    ∃u:Paper.SU2,u.val=
      actualFirstProtectedNormalizedMean432 (∑d,(w d:ℂ) • fundamental (X d)):=by
  refine ⟨HeldHaar.ownerLink (normalizedGroup (actualAvg X w) hz),?_⟩
  rw [actualFirstProtectedNormalizedGroupMatrix432 X w hz]
  rfl

/-- Same original nonzero guard relative to one true physical
reference unit q, not necessarily identity in the held gauge. -/
theorem actualFirstAvgNonzeroNearReference432 (X:D→SU2)(w:D→ℝ)
    (hw:∀d,0≤w d)(hs:∑d,w d=1)(q:SU2)
    (hsmall:∑d,w d*chord (X d*q⁻¹)<1):actualAvg X w≠0:=by
  have h:(actualAvg X w-qvec q)=∑d,w d • (qvec (X d)-qvec q):=by
    unfold actualAvg
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hs,one_smul]
  have hb:‖actualAvg X w-qvec q‖≤∑d,w d*chord (X d*q⁻¹):=by
    rw [h]
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl
    intro d _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw d),relativeChordEuclidean]
  intro hz
  rw [hz,zero_sub,norm_neg,qvecNorm] at hb
  linarith

variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "B" => RegisteredBond M.val

def actualFirstMeasuredConnectorGroup432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)
    (h:H)(b:B)(d:ActualFirstVariableOffsetChoice step.L step.J):SU2:=
  let R:=T.data h b
  let Vbar:=sourceConfig N cutN
    (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
  actualFirstProtectedConnectorGroup432 Vbar R.rootL R.rootR R.lift R.σL R.σR
    0 R.zL R.zR R.r0 step.L step.J R.axis R.member d

/-- Literal actual measured table hUnit from same group roster's
nonzero quaternion mean. Actual strict original small branch
proves nonzero via previous relative-reference guard. -/
theorem actualFirstMeasuredReferenceUnitFromRoster432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
    (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)
    (h:H)(b:B)
    (hz:actualAvg (actualFirstMeasuredConnectorGroup432 step hNM cutN centerMID Ucopy T h b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0):
    ∃u:Paper.SU2,u.val=actualFirstMeasuredReferencePredictorMatrix432 N M T h b:=by
  let X:=actualFirstMeasuredConnectorGroup432 step hNM cutN centerMID Ucopy T h b
  let w:=fun _:ActualFirstVariableOffsetChoice step.L step.J=>(1:ℝ)/(step.L:ℝ)^(4*step.J)
  have hg:=actualFirstProtectedNormalizedGroupWitness432 X w hz
  unfold actualFirstMeasuredReferencePredictorMatrix432 actualFirstReferencePredictorMatrix432
  rw [actualFirstProtectedConnectorGroupMeanMatrix432]
  obtain ⟨u,hu⟩:=hg
  refine ⟨u,?_⟩
  rw [hu]
  congr 1
  simp only [X,w,actualFirstMeasuredConnectorGroup432,Finset.smul_sum]
  push_cast
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstProtectedNormalizedGroupWitness432
