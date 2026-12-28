import XuGap.ActualCenteredLabelPoint
import XuGap.ContinuumSector
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (X:ContinuumSector S L ι) (P:PointMultiplet X.fields.susy V SpaceTest)
 (K:ActualPointCompactRegistration X.fields P) (one φ:V)
 (hOne:∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
    P.smear f false one=(∫ x,f x) • (1:Module.End ℂ S.resolution.smooth))
def actualVacuumLabelValue:ℂ:=(X.fields.form (K.label false φ)).read 0 X.fields.vacuum X.fields.vacuum
def actualCenteredLabel:V:=φ-(actualVacuumLabelValue X P K φ) • one
theorem actualVacuumLabelValue_read (x:Momentum):
    (X.fields.form (K.label false φ)).read x X.fields.vacuum X.fields.vacuum=
      actualVacuumLabelValue X P K φ:=by
  have hfix:S.translate x X.fields.vacuum=X.fields.vacuum:=by
    apply Subtype.ext
    exact S.fixed_of_ground X.ground (splitPosition x)
  have h:=X.translate (K.label false φ) 0 x X.fields.vacuum X.fields.vacuum
  simpa only [zero_add,hfix] using h
include hOne in
theorem actualCenteredLabel_vacuum (x:Momentum):
    (X.fields.form (K.label false (actualCenteredLabel X P K one φ))).read x
      X.fields.vacuum X.fields.vacuum=0:=by
  unfold actualCenteredLabel
  rw [actualCenteredLabel_read X.fields P K one φ _ hOne,actualVacuumLabelValue_read X P K φ,
    inner_self_eq_norm_sq_to_K, X.fields.normalized]
  simp
#print axioms XuGap.actualVacuumLabelValue_read
#print axioms XuGap.actualCenteredLabel_vacuum
end XuGap
