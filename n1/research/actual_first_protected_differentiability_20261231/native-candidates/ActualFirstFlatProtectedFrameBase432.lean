import ActualFirstProtectedReferenceDQ432
import ActualFrameExpScalarAndChord432
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Actual same-tag EMPTY flat protected frame and predictor base.
Literal group matrices/path products are identity at zero logs.
Zero frame is a true nonnegative objective minimum, hence actual
completed Y vanishes. No derivative supplier needed for this
minimum identity (fderiv totalized). The local positive Hessian
and analytic physical branch identification use original proofs. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualFirstFrameExpZero432:actualFrameExp (0:Fin 3→ℝ)=1:=by
  have hcos:actualFrameCosSeries 0=1:=by simpa using actualFrameCosSquareEval 0
  simp [actualFrameExp,actualFrameLie,hcos]

theorem actualFirstFlatFramePath432 (x:Site n)(p:List Step):
    actualFramePathMatrix (fun _=>1) (0:ActualFrameInput n) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    cases s <;> simp [actualFramePathMatrix,actualFrameStepMatrix,ih,
      actualFirstFrameExpZero432,fund_one]

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFirstFlatFramePair432
    (W:ActualFramePairRoutes n I J)(x u:I)(o:J):
    actualFramePairMatrix (fun _=>1) W (0:ActualFrameInput n) x u o=1:=by
  simp [actualFramePairMatrix,actualFirstFlatFramePath432]

theorem actualFirstFlatFrameObjectiveZero432 (W:ActualFramePairRoutes n I J):
    actualFrameObjective (fun _=>1) W (0:ActualFrameInput n) (0:FrameVec I)=0:=by
  simp [actualFrameObjective,actualFirstFlatFramePair432,actualFirstFrameExpZero432,
    traceReal,Matrix.trace,Fin.sum_univ_two]

/-- Every actual complete pair cost at flat is nonnegative for
arbitrary real frame coordinates, since actual entire exp
realizes the true compact SU2 group. -/
theorem actualFirstFlatFrameObjectiveNonneg432
    (W:ActualFramePairRoutes n I J)(hw:∀o,0≤W.weight o)(z:FrameVec I):
    0≤actualFrameObjective (fun _=>1) W (0:ActualFrameInput n) z:=by
  unfold actualFrameObjective
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro u _
  apply Finset.sum_nonneg
  intro o _
  apply mul_nonneg (hw o)
  rw [actualFirstFlatFramePair432,mul_one,←actualFrameExpGroupMatrix,
    ←actualFrameExpGroupMatrix,←fund_mul]
  let g:=actualFrameExpGroup (fun c=>z (x,c))*actualFrameExpGroup (fun c=>-z (u,c))
  change 0≤1-(1/2:ℝ)*traceReal (fundamental g)
  have he:1-(1/2:ℝ)*traceReal (fundamental g)=chord g^2/2:=by
    rw [chord_sq,traceReal_eq]
    ring
  rw [he]
  positivity

/-- Actual complete mean-zero Y of the genuine flat record is
zero at z=0 by the global objective minimum. No arbitrary
numerical Ahat root or placeholder matrix. -/
open Filter Topology in
theorem actualFirstFlatFrameYZero432
    (W:ActualFramePairRoutes n I J)(hw:∀o,0≤W.weight o):
    actualFrameY (fun _=>1) W (0:ActualFrameInput n) (0:FrameVec I)=0:=by
  have hmin:IsLocalMin
      (fun z=>actualFrameObjective (fun _=>1) W (0:ActualFrameInput n) z)
      (0:FrameVec I):=by
    exact Filter.Eventually.of_forall (fun z=>by
      rw [actualFirstFlatFrameObjectiveZero432]
      exact actualFirstFlatFrameObjectiveNonneg432 W hw z)
  have hd:=hmin.fderiv_eq_zero
  unfold actualFrameY actualFrameGradient
  simp [hd]

/-- Actual same-tag full ordered predictor connector mean at flat:
every literal rooted-frame/path group matrix is identity, each
of L^(4J) ordered choices kept once at weight L^(-4J). -/
theorem actualFirstFlatProtectedConnectorMean432
    (rootL rootR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (L J:ℕ)(hL:0<L)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I):
    actualFirstProtectedConnectorMean432 (fun _=>1) rootL rootR lift σL σR
      (0:ActualFrameInput n) (0:FrameVec I) (0:FrameVec I) r0 L J
      axis member=1:=by
  classical
  have hc:Fintype.card (ActualFirstVariableOffsetChoice L J)=L^(4*J):=by
    simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul]
  have hn:(L:ℂ)^(4*J)≠0:=pow_ne_zero _ (by exact_mod_cast (ne_of_gt hL))
  simp only [actualFirstProtectedConnectorMean432,actualFirstProtectedRootFrameMatrix432,
    actualFirstProtectedRootFrameInverse432,Pi.zero_apply,neg_zero,
    actualFirstFrameExpZero432,actualFirstFlatFramePath432,mul_one,one_mul]
  rw [Finset.sum_const,Finset.card_univ,hc]
  ext i j
  by_cases hij:i=j <;> simp [Matrix.smul_apply,Matrix.one_apply,hij,hn] <;> field_simp [hn]

/-- Actual normalized quaternion mean of identity is identity;
normalization does not insert a second sample-count scalar. -/
theorem actualFirstFlatNormalizedMean432:
    actualFirstProtectedNormalizedMean432 (1:Mat2)=1:=by
  norm_num [actualFirstProtectedNormalizedMean432,Matrix.trace,Fin.sum_univ_two]

/-- Same-tag true physical flat copied field pushes exactly to
native identity on MID; no nonflat active/holes carried here. -/
theorem actualFirstFlatMIDCopy432 (N:ℕ+)(cutN:Paper.Lattice N):
    sourceConfig N cutN (Paper.fermionLinks (Paper.trivialField (N*2)))=
      (fun _=>1:Config N.val):=by
  funext e
  simp only [sourceConfig,Paper.fermionLinks,Paper.trivialField,mul_one]
  rfl

/-- Actual recorded reference patch at flat, with both true
normalized stationary frame roots zero, gives actual Q=I. -/
theorem actualFirstFlatReferencePredictor432 (N:ℕ+)(cutN:Paper.Lattice N)
    (L J:ℕ)(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hzL:D.zL=0)(hzR:D.zR=0):
    actualFirstReferencePredictorMatrix432 N cutN
      (Paper.trivialField (N*2)) D=1:=by
  unfold actualFirstReferencePredictorMatrix432
  rw [actualFirstFlatMIDCopy432,hzL,hzR,
    actualFirstFlatProtectedConnectorMean432 D.rootL D.rootR D.lift D.σL D.σR
      D.r0 L J hL D.axis D.member,actualFirstFlatNormalizedMean432]


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatFrameYZero432
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatProtectedConnectorMean432

#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatReferencePredictor432
