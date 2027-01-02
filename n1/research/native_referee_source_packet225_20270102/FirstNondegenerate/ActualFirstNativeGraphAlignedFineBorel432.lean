import ActualFirstNativeGraphRepairFieldBorel432
import ActualFirstNativeGraphFiniteScheduleBorel432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
  XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851 MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Cell Z:Type}[MeasurableSpace Z]
theorem actualFirstNativeInverseFrameMeasurable432(g:Z → Site n → SU2) (hg:Measurable g):
    Measurable (fun z x=>(g z x)⁻¹) := by
  apply measurable_pi_lambda
  intro x
  exact ((measurable_pi_apply x).comp hg).inv
theorem actualFirstNativeUndoPathFamilyMeasurable432(U:Z → Config n) (hU:Measurable U)
    (root:Site n → Site n) (route:Site n → List Step):
    Measurable (fun z x=>(signedTransport (U z) (root x) (route x))⁻¹) := by
  apply measurable_pi_lambda
  intro x
  exact ((actualFirstNativeSignedTransportMeasurable432 (root x) (route x)).comp hU).inv
theorem actualFirstNativeCenteredReplicaMeasurable432(L:ℕ) (U:Z → Config m) (hU:Measurable U):
    Measurable (fun z=>(centeredReplica L (U z):Config n)) := by
  apply measurable_pi_lambda
  intro e
  by_cases h:crosses L e.1 e.2
  · simp only [centeredReplica,if_pos h]
    exact (measurable_pi_apply (physicalParent L e.1,e.2)).comp hU
  · simp only [centeredReplica,if_neg h]
    exact measurable_const

theorem actualFirstNativeFramedGeneratedReferenceMeasurable432
    (C:CellComplex (n := n) (Cell := Cell)) (f:Site n → SU2)
    (U:Z → Config n) (hU:Measurable U) (a:ℝ) (R:ℕ → ℝ) (rank:Cell → ℕ)
    (net:Cell → List (Site n → SU2)) (K:ℕ):
    Measurable (fun z=>gaugeFrame f (generatedReference C (gaugeFrame (fun x=>(f x)⁻¹) (U z)) a R rank net K)) := 
  actualFirstNativeGaugeFrameMeasurable432 _ _ measurable_const
    ((actualFirstNativeGeneratedReferenceMeasurable432 C a R rank net K).comp
      (actualFirstNativeGaugeFrameMeasurable432 _ _ measurable_const hU))

theorem actualFirstNativeAlignedFineReadMeasurable432
    (L:ℕ) (U:Z → Config m) (V Vs:Z → Config n)
    (hU:Measurable U) (hV:Measurable V) (hVs:Measurable Vs)
    (root:Site n → Site n) (route:Site n → List Step) (d0:ℝ) (χ:ℝ → ℝ) (hχ:Measurable χ):
    Measurable (fun z=>gaugeFrame (fun x=>(signedTransport (V z) (root x) (route x))⁻¹)
      (clippedField (gaugeFrame (fun x=>((signedTransport (Vs z) (root x) (route x))⁻¹)⁻¹) (Vs z))
        (centeredReplica L (U z)) d0 χ)) := by
  exact actualFirstNativeGaugeFrameMeasurable432 _ _
    (actualFirstNativeUndoPathFamilyMeasurable432 V hV root route)
    (actualFirstNativeClippedFieldMeasurable432 _ _
      (actualFirstNativeGaugeFrameMeasurable432 _ _
        (actualFirstNativeInverseFrameMeasurable432 _ (actualFirstNativeUndoPathFamilyMeasurable432 Vs hVs root route)) hVs)
      (actualFirstNativeCenteredReplicaMeasurable432 L U hU) d0 χ hχ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFramedGeneratedReferenceMeasurable432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAlignedFineReadMeasurable432
