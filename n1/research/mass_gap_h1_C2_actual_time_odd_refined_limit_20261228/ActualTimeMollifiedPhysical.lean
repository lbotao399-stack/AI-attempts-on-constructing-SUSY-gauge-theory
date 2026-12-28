import XuGap.ActualBlockMapPhysicalRead
import XuGap.ActualTimeMollifiedRead
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι) (i:ι) (f:TimeTest)
 (y:Spatial) {r:ℝ} (hf:Function.support ⇑f⊆closedBall (0:ℝ) r)
theorem actualPointTimeSpatial_eq_smear (n:ℕ):
    (actualPointTimeSpatialMap X i f y n).linear S.resolution=
      (X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act:=by
  unfold actualPointTimeSpatialMap actualBlockSeqMap
  apply actualBlockMap_eq_physical
  · intro j k u v
    exact actualTimeMollified_matrix X i f n j k hf y u v
  · exact actualSpectralSlice_hermitian (S:=S)
theorem actualTimeMollifiedPhysical_p_limit (p:ℕ) (v:S.resolution.smooth):
    Tendsto (fun n=>S.resolution.pieces.p p (((X.fields.smear i (actualTimeMollifiedProfile n f hf y)).act v)-
      (actualPointTimeMap (X.fields.form i) f y).linear S.resolution v)) atTop (𝓝 0):=by
  simp_rw [←actualPointTimeSpatial_eq_smear X i f y hf]
  exact actualPointTimeSpatial_p_limit X i f y p v
#print axioms XuGap.actualPointTimeSpatial_eq_smear
#print axioms XuGap.actualTimeMollifiedPhysical_p_limit
end XuGap
