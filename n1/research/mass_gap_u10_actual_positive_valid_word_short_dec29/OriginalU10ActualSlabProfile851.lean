import XuGap.OriginalU10FreeBumpDilation851
import XuGap.OriginalU10FixedSlabBack851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
/-- Original oriented Euclidean time x_4 is coordinate 0; keep the
actual spatial coordinate and set the real-time translation to zero. -/
def originalU10SlabSpace851 (x:Momentum):Momentum:=
  x-EuclideanSpace.single (0:Fin 4) (x 0)
theorem originalU10SlabSpace_time851 (x:Momentum):originalU10SlabSpace851 x 0=0:=by
  simp [originalU10SlabSpace851,PiLp.sub_apply,EuclideanSpace.single_apply]
theorem originalU10SlabSpace_cont851:Continuous originalU10SlabSpace851:=by
  unfold originalU10SlabSpace851
  have hs:Isometry (EuclideanSpace.single (0:Fin 4):ℝ→Momentum):=isometry_iff_dist_eq.2 (EuclideanSpace.dist_single_same _)
  exact continuous_id.sub (hs.continuous.comp (by fun_prop))
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (i:ι) (b:ContDiffBump actualFreeOddCenter) (a δ:ℝ) (ha:0<a)(hδ:0<δ)
 (z:Momentum)
 (hm:∀ x, b.normed volume x ≠ 0 → δ ≤ x 0 ∧ δ ≤ 1 - x 0)
 (hz:z 0=0)
/-- Actual normalized original Short positive-time profile at scale a
and original label i (to be the measured I_q label). No independent O. -/
def originalU10ActualSlab851:H→L[ℂ]H:=
  originalU10FixedSlab851 (M i) (a*δ) a (mul_pos ha hδ)
    (fun x=>x 0) originalU10SlabSpace851 (by fun_prop) originalU10SlabSpace_cont851
    (originalU10PhysicalBump851 b a z) (originalU10PhysicalBump_cont851 b a z)
    (originalU10PhysicalBump_compact851 b a ha z)
include hm hz in
theorem originalU10ActualSlab_read851 (u v:H):
    ⟪u,originalU10ActualSlab851 M i b a δ ha hδ z v⟫_ℂ=
      ∫ x,originalU10PhysicalBump851 b a z x*
      ⟪u,originalU10SlabPointKernel851 (M i) (x 0-a*δ) (a*δ)
        (a-x 0-a*δ) (originalU10SlabSpace851 x) v⟫_ℂ ∂volume:=by
  unfold originalU10ActualSlab851
  apply originalU10FixedSlab_read851
  exact originalU10PhysicalBump_margin851 b a ha z δ hm hz
/-- Literal original reflected profile, same physical a,z,b, field adjoint. -/
def originalU10ActualSlabBack851:H→L[ℂ]H:=
  originalU10FixedSlabBack851 F M i (a*δ) a (mul_pos ha hδ)
    (fun x=>x 0) originalU10SlabSpace851 (by fun_prop) originalU10SlabSpace_cont851
    (originalU10PhysicalBump851 b a z) (originalU10PhysicalBump_cont851 b a z)
    (originalU10PhysicalBump_compact851 b a ha z)
include hM in
theorem originalU10ActualSlab_back851:
    ContinuousLinearMap.adjoint (originalU10ActualSlab851 M i b a δ ha hδ z)=
      originalU10ActualSlabBack851 F M i b a δ ha hδ z:=by
  exact originalU10FixedSlab_back851 F M hM _ _ _ _ _ _ _ _ _ _ _
#print axioms originalU10SlabSpace_time851
#print axioms originalU10SlabSpace_cont851
#print axioms originalU10ActualSlab_read851
#print axioms originalU10ActualSlab_back851
end
end XuGap.NativeSchwartz
