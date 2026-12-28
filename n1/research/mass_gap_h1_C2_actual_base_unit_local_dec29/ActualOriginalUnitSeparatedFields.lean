import XuGap.ActualOriginalUnitTimeLocal
import XuGap.ActualUnitTimeFieldConstructed
noncomputable section
open Set Metric Real
open scoped SchwartzMap
namespace XuGap
variable {H ι L J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (idx:J→ι) (y:J→Spatial) (b:ContDiffBump (0:ℝ))
 (hsep:∀ i j:J,i≠j→6*b.rOut<‖y i-y j‖)
 {d:ℕ} {K:ℝ} (hK:0≤K)
 (hPoly:∀ i e,0≤e→∀ x,‖physicalPoint (X.fields.form (idx i)) e x‖≤K*(1+e)^d)
def actualOriginalUnitSeparatedFields:SeparatedFields J S.resolution.pieces d (K*3^d) b where
  field i:=actualUnitTimeField_constructed (X.fields.form (idx i)) (X.translate (idx i)) (y i) hK (hPoly i)
  odd i:=X.fields.parity (idx i)
  spectral i:=actualUnitTimeField_constructed_spectral _ (X.translate (idx i)) _ hK _
  commute i j hij f g hf hg:=by
    have hF:Function.support ⇑f⊆closedBall (0:ℝ) b.rOut:=by
      intro t ht
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      exact (lt_of_not_ge (fun h=>ht (hf t h))).le
    have hG:Function.support ⇑g⊆closedBall (0:ℝ) b.rOut:=by
      intro t ht
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      exact (lt_of_not_ge (fun h=>ht (hg t h))).le
    exact actualOriginalUnitTime_local X (idx i) (idx j) (y i) (y j) f g hF hG (hsep i j hij)
#print axioms XuGap.actualOriginalUnitSeparatedFields
end XuGap
