import Step05ActualFirstCompactClipBorel432
import OriginalActualRepairFramedJointMeasurable851
import ActualOccupiedHeldPhysicalRepairPair432

/-! Genuine first original repair fields and raw/reference
relative clips on the one selected chart. Full actual ordered
net/rank/ξ and its negative tests are retained as the selected
record. Borel, not a smooth selector or physical measure change. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairReferenceSchedule851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairScheduleMeasurable851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairClippedField851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{n m:ℕ}[NeZero n][NeZero m]

theorem actualFirstSelectedRepairBorel432 {Cell:Type}
    (C:CellComplex (n:=n)(Cell:=Cell))(a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)
    (net:Cell→List (Site n→SU2))(K:ℕ)
    (U:Z→Config n)(hU:Measurable U)(g:Z→Site n→SU2)(hg:Measurable g):
    Measurable (fun z=>actualOccupiedReferenceField (U z) (g z) C a
      (scheduleFrames C (gaugeFrame (g z) (U z)) a R rank net K)):=by
  have h1:Measurable (fun z=>gaugeFrame (g z) (U z)):=
    gaugeFrameJointMeasurable.comp (hg.prodMk hU)
  have h2:Measurable (fun z=>generatedReference C (gaugeFrame (g z) (U z)) a R rank net K):=
    (generatedReferenceMeasurable C a R rank net K).comp h1
  have hgi:Measurable (fun z x=>(g z x)⁻¹):=by
    apply measurable_pi_lambda _
    intro x
    exact ((measurable_pi_apply x).comp hg).inv
  exact gaugeFrameJointMeasurable.comp (hgi.prodMk h2)

theorem actualFirstSignedTransportBorel432
    (U:Z→Config n)(hU:Measurable U)(x:Site n)(p:List Step):
    Measurable (fun z=>signedTransport (U z) x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons a p ih=>
    have hStep:Measurable (fun z=>stepUnit (U z) x a):=by
      cases a with
      | inl j=>exact (measurable_pi_apply _).comp hU
      | inr j=>exact ((measurable_pi_apply _).comp hU).inv
    exact hStep.mul (ih (stepEnd x a))

theorem actualFirstAuxiliaryUndoFrameBorel432
    (U:Z→Config n)(hU:Measurable U)(F:ActualAuxiliaryForestPaths n):
    Measurable (fun z=>actualAuxiliaryUndoFrame (U z) F):=by
  apply measurable_pi_lambda _
  intro x
  exact (actualFirstSignedTransportBorel432 U hU (F.root x) (F.route x)).inv

theorem actualFirstCenteredReplicaBorel432 (L:ℕ)(U:Z→Config m)(hU:Measurable U):
    Measurable (fun z=>centeredReplica L (U z):Config n):=by
  apply measurable_pi_lambda _
  intro e
  by_cases h:crosses L e.1 e.2
  · simp only [centeredReplica,if_pos h]
    exact (measurable_pi_apply _).comp hU
  · simp only [centeredReplica,if_neg h]
    exact measurable_const

theorem actualFirstClippedFieldBorel432 (V R:Z→Config n)(hV:Measurable V)(hR:Measurable R)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>clippedField (V z) (R z) d0 χ):=by
  apply measurable_pi_lambda _
  intro e
  unfold clippedField
  have hVe:Measurable (fun z=>V z e):=(measurable_pi_apply e).comp hV
  have hRe:Measurable (fun z=>R z e):=(measurable_pi_apply e).comp hR
  exact (actualFirstCompactClipBorel432 _ (hVe.mul hRe.inv) d0 χ hχ).mul hRe

theorem actualFirstRepairedFineBorel432 (L:ℕ)(Ustar:Z→Config m)(V:Z→Config n)
    (g:Z→Site n→SU2)(hU:Measurable Ustar)(hV:Measurable V)(hg:Measurable g)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    Measurable (fun z=>repairedFine L (Ustar z) (V z) (g z) d0 χ):=by
  have hgi:Measurable (fun z x=>(g z x)⁻¹):=by
    apply measurable_pi_lambda _
    intro x
    exact ((measurable_pi_apply x).comp hg).inv
  have hRaw:Measurable (fun z=>gaugeFrame (fun x=>(g z x)⁻¹) (V z)):=
    gaugeFrameJointMeasurable.comp (hgi.prodMk hV)
  have hRep:=actualFirstCenteredReplicaBorel432 (n:=n) L Ustar hU
  have hClip:=actualFirstClippedFieldBorel432 _ _ hRaw hRep d0 χ hχ
  exact gaugeFrameJointMeasurable.comp (hg.prodMk hClip)

end
end Step17Source.Occupied.Marked
