import ActualOldNativeOriginalWickBaseMeasurable432
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
  ActualWickUniqueness851 ActualRecordPathAssignments851 ActualSignedWickAssignmentRead851
  ActualOrderedPathProduct851 ActualExteriorCoefficientRead851 ActualGeneratedPathRow851
  XuGap.MagneticGrid
open MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
theorem actualOldNativeOriginalWickClippedMeasurable432
    (a:Z→∀i,O i→ℂ)(c:Z→∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)
    (ha:∀i p,Measurable (fun z=>a z i p))(hc:∀i j p,Measurable (fun z=>c z i j p))
    (out:Finset Out)(scalar:Z→ℂ)(hs:Measurable scalar)
    (rare:Z→Prop)[∀z,Decidable (rare z)](hr:MeasurableSet {z:Z|rare z}):
    Measurable (fun z=>if rare z then scalar z*originalActualBaseRead (a z) (c z) target h out else 0):=by
  exact (hs.mul (actualOldNativeOriginalWickBaseMeasurable432 a c target h ha hc out)).piecewise hr measurable_const
end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualOldNativeOriginalWickClippedMeasurable432
