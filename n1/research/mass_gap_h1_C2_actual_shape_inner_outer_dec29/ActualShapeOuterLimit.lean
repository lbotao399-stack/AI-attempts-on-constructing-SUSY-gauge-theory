import XuGap.ActualShapeUnitTimeMap
import XuGap.ActualShapeSmoothApprox
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (y:Spatial) (f:TimeTest)
 (g:ℕ→SpaceTest) (e:ℕ→ℝ)
 (he:∀ n,0≤e n) (ht:Tendsto e atTop (𝓝 0))
 (hmass:∀ n,∫ x,g n x=1) (hnorm:∀ n,∫ x,‖g n x‖≤1)
 (hsupp:∀ n x,g n x≠0→‖x‖≤e n)
include he ht hmass hnorm hsupp hT in
theorem actualShapeOuter_limit:
    SmoothApprox S.resolution.pieces (fun n=>actualUnitTimeMap (actualShapeAveragePointForm S F (g n)) y f)
      (actualUnitTimeMap F y f):=by
  have hReg:=actualUnitTimeMap_regular F y f
  obtain ⟨q,C,hC,h⟩:=hReg.shift_bound S
  have hI (n:ℕ) (v:S.resolution.smooth):
      Integrable (fun x=>g n x • (S.shiftCore x (actualUnitTimeMap F y f) v:H)):=by
    refine ((g n).integrable.norm.mul_const (C*S.resolution.pieces.p q v)).mono'
      ((g n).continuous.smul (hReg.shift_cont S v)).aestronglyMeasurable
      (Eventually.of_forall fun x=>?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
  exact actualShapeSmoothApprox S hReg _ (fun n x=>g n x) e he ht (fun n=>(g n).integrable)
    hmass hnorm hsupp hI (fun n v=>actualShapeUnitTimeMap_H F hT f y (g n) v)
#print axioms XuGap.actualShapeOuter_limit
end XuGap
