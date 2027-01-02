import ActualFirstFlatProtectedMeanTangentCore432
import ActualOldFramePathEntrySmooth432
import Step05ActualNativeRawRootedPhysicalSmoothDirect432

/-! Genuine actual original protected ordered connector mean as
joint function of independent physical fine input and the two
actual endpoint frame logs. Smooth all matrix entries from the
literal six factors and normalized finite original J-fold mean. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "Z"=>FrameVec I
local notation "A0"=>ActualFrameInput N.val
local notation "E"=>A0×Z×Z
local notation "U0"=>(fun (_:Link N.val)=>(1:SU2))

def actualFirstProtectedJointMean432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(u:E):Mat2:=
  actualFirstProtectedConnectorMean432 U0 D.rootL D.rootR D.lift D.σL D.σR
    u.1 u.2.1 u.2.2 D.r0 L J D.axis D.member

theorem actualFirstProtectedJointPathSmooth432(x:Site N.val)(p:List Step)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun u:E=>actualFramePathMatrix U0 u.1 x p i j):=by
  have hP:ContDiff ℝ ⊤ (fun a:A0=>actualFramePathMatrix U0 a x p i j):=by
    simp_rw [←actualFramePathGroupRead432,←rawTopNativeRawInsertedPathGroup432]
    exact rawTopNativeRawInsertedPathEntrySmooth432 U0 x p i j
  exact hP.comp contDiff_fst

theorem actualFirstProtectedRootFrameJointSmooth432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun u:E=>actualFirstProtectedRootFrameMatrix432 U0 D.rootL D.lift D.σL u.1 u.2.1 D.r0 x i j):=by
  unfold actualFirstProtectedRootFrameMatrix432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact (actualFrameExpEntrySmooth432 i j).comp (by fun_prop)
    · intro i j
      exact (actualFrameExpEntrySmooth432 i j).comp (by fun_prop)
  · intro i j
    exact actualFirstProtectedJointPathSmooth432 N D.rootL (actualOrderedLiftRoute D.σL (D.lift x)) i j

theorem actualFirstProtectedRootInverseJointSmooth432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun u:E=>actualFirstProtectedRootFrameInverse432 U0 D.rootR D.lift D.σR u.1 u.2.2 D.r0 x i j):=by
  unfold actualFirstProtectedRootFrameInverse432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      exact actualFirstProtectedJointPathSmooth432 N (endSigned D.rootR (actualOrderedLiftRoute D.σR (D.lift x)))
        (reverseGaugeRoute (actualOrderedLiftRoute D.σR (D.lift x))) i j
    · intro i j
      exact (actualFrameExpEntrySmooth432 i j).comp (by fun_prop)
  · intro i j
    exact (actualFrameExpEntrySmooth432 i j).comp (by fun_prop)

theorem actualFirstProtectedJointMeanSmooth432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun u:E=>actualFirstProtectedJointMean432 N D u i j):=by
  unfold actualFirstProtectedJointMean432 actualFirstProtectedConnectorMean432
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro d _
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · exact actualFirstProtectedRootFrameJointSmooth432 N D (D.member d)
    · intro i j
      exact actualFirstProtectedJointPathSmooth432 N (endSigned D.rootL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl D.axis)) i j
  · exact actualFirstProtectedRootInverseJointSmooth432 N D (D.member d)

theorem actualFirstProtectedJointMeanZero432(hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):
    actualFirstProtectedJointMean432 N D 0=1:=by
  have h:=actualOldFlatProtectedMeanEq432 N D (0:A0) 0
  rw [actualOldFlatProtectedMeanZero432 N hL D 0,zero_smul,zero_smul,zero_smul] at h
  exact h.symm

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstProtectedJointMeanSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualFirstProtectedJointMeanZero432
