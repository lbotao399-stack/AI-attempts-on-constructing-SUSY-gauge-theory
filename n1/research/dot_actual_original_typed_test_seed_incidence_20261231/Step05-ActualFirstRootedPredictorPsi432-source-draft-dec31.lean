import OriginalActualNativeSignedRootedPredictor851
import ActualFirstVariableSameXBank432
import ActualFirstRecordRootedBondFlatResponse432
import Mathlib.Tactic

/-! Original §8.7 actual rooted predictor Qr=Q1+d ψ. Uses the
literal native rootedBond full frameResponse/ordered sample formula,
same actual weights and root indices, no independent Q fit. The
actual first hard Q1 physical gradient chain is separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
variable {S T J K I:Type*}[Fintype S][Nonempty S][Fintype T][Nonempty T]
  [Fintype J][Fintype K][Fintype I]

def actualFirstRootPsi432 (site:S→Site n)(path:S→S→J→List Step)
    (w:J→ℝ)(root:S)(sample:I→S)(weight:I→ℝ)(a:Cochain n):ℝ:=
  frameResponse site path w a root-
    ∑i:I,weight i*frameResponse site path w a (sample i)

def actualFirstCenteredConnectorQ1432 (site:S→Site n)(left:I→S)
    (conn:I→List Step)(weight:I→ℝ)(a:Cochain n):ℝ:=
  ∑i:I,weight i*sumSigned a (site (left i)) (conn i)

/-- Exact original weighted frame recenter cancellation: same
complete original sample list and weights, Qr=Q1+ψ_R−ψ_L. -/
theorem actualFirstRootedPredictorPsi_eq432
    (site:S→Site n)(site':T→Site n)
    (path:S→S→J→List Step)(path':T→T→K→List Step)
    (w:J→ℝ)(w':K→ℝ)(root:S)(root':T)
    (left:I→S)(right:I→T)(conn:I→List Step)(weight:I→ℝ)
    (hw:∑i:I,weight i=1)(a:Cochain n):
    rootedBond site site' path path' w w' root root' left right conn weight a=
      actualFirstCenteredConnectorQ1432 site left conn weight a+
      actualFirstRootPsi432 site' path' w' root' right weight a-
      actualFirstRootPsi432 site path w root left weight a:=by
  unfold rootedBond actualFirstCenteredConnectorQ1432 actualFirstRootPsi432
  simp_rw [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [←Finset.sum_mul,←Finset.sum_mul,hw,one_mul,one_mul]
  ring

/-- Exact original J-fold sample normalization, counting repeated
offset outcomes before numerical coordinate collisions. -/
theorem actualFirstPsiOffsetWeightSum432 (L J:ℕ)(hL:0<L):
    (∑_d:ActualFirstVariableOffsetChoice L J, (1/(L:ℝ)^(4*J)))=1:=by
  simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul,show (L:ℝ)≠0 by positivity]

section ActualRecord
open Step17Source.Occupied.Marked
variable {N:ℕ+}{P:Type*}[Fintype P][Nonempty P][DecidableEq P]
variable {L J0:ℕ}
variable (D:ActualFirstProtectedBondRecord432 N (I:=P) L J0)

def actualFirstRecordPsiLeft432 (a:Cochain N.val):ℝ:=
  let W:=actualOrderedFrameTable D.rootL D.lift D.σL
  actualFirstRootPsi432 W.site W.pair W.weight D.r0 D.member
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J0)) a

def actualFirstRecordPsiRight432 (a:Cochain N.val):ℝ:=
  let W:=actualOrderedFrameTable D.rootR D.lift D.σR
  actualFirstRootPsi432 W.site W.pair W.weight D.r0 D.member
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J0)) a

def actualFirstRecordCenteredQ1432 (a:Cochain N.val):ℝ:=
  let W:=actualOrderedFrameTable D.rootL D.lift D.σL
  actualFirstCenteredConnectorQ1432 W.site D.member
    (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J0)) a

/-- Exact actual recorded two-patch predictor response at one bond,
with the actual J-fold weight theorem from existing native record.
The global site-sharing receipt is independent and essential. -/
theorem actualFirstRecordRootedPsi_eq432 (hL:0<L)(a:Cochain N.val):
    actualFirstRecordRootedBondLinear432 D a=
      actualFirstRecordCenteredQ1432 D a+
      actualFirstRecordPsiRight432 D a-actualFirstRecordPsiLeft432 D a:=by
  unfold actualFirstRecordRootedBondLinear432 actualFirstRecordCenteredQ1432
    actualFirstRecordPsiRight432 actualFirstRecordPsiLeft432
  exact actualFirstRootedPredictorPsi_eq432 _ _ _ _ _ _ _ _ _ _ _ _
    (actualFirstRecordOffsetWeight432 (J:=J0) hL) a

/-- Literal original shared-site fact required for a single ψ field.
It cannot be inferred just from equal physical root site or equal
numerical predictor outputs of independently supplied bond tables. -/
theorem actualFirstRecordPsiShared432 (hL:0<L)(a:Cochain N.val)
    (ψ:Site N.val→ℝ)
    (hleft:actualFirstRecordPsiLeft432 D a=ψ D.rootL)
    (hright:actualFirstRecordPsiRight432 D a=ψ D.rootR):
    actualFirstRecordRootedBondLinear432 D a=
      actualFirstRecordCenteredQ1432 D a+ψ D.rootR-ψ D.rootL:=by
  rw [actualFirstRecordRootedPsi_eq432 D hL a,hleft,hright]
end ActualRecord

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRootedPredictorPsi_eq432
