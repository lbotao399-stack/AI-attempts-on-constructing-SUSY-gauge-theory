import XuGap.ActualGraphLimitLocal
import XuGap.ActualPairCenterSplit
import XuGap.ActualPairUniformRegular
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)
theorem ActualGraphConverges.scalarId {c:ℕ→ℂ} {z:ℂ} (h:Tendsto c atTop (𝓝 z)):
    ActualGraphConverges S (fun n=>c n • (1:Module.End ℂ S.resolution.smooth)) (z • 1):=by
  intro m v
  simp_rw [LinearMap.smul_apply,Module.End.one_apply,←sub_smul,map_smul_eq_mul]
  have h':Tendsto (fun n=>‖c n-z‖) atTop (𝓝 0):=tendsto_iff_norm_sub_tendsto_zero.mp h
  simpa using h'.mul_const (S.resolution.pieces.p m v)
variable [CompleteSpace H] {ι L:Type*} [Group L] [TopologicalSpace L] (X:ContinuumSector S L ι)
theorem ActualGraphConverges.centered {D:ℕ→Module.End ℂ S.resolution.smooth} {A:Module.End ℂ S.resolution.smooth}
    (hD:ActualGraphConverges S D A):
    ActualGraphConverges S (fun n=>actualCenteredCore X (D n)) (actualCenteredCore X A):=by
  unfold actualCenteredCore
  apply ActualGraphConverges.sub S hD
  apply ActualGraphConverges.scalarId S
  exact tendsto_const_nhds.inner (ActualGraphConverges.norm S hD X.fields.vacuum)
#print axioms XuGap.ActualGraphConverges.scalarId
#print axioms XuGap.ActualGraphConverges.centered
end XuGap
