import XuGap.MagneticNeutralRectangle947
import XuGap.MagneticPhysicalScalarSlices947
namespace XuGap.MagneticNeutralPhysicalSlot947
noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.MagneticNeutralRectangle947 XuGap.MagneticLandauNormIdentity947 XuGap.NativeGridHaar947
open XuGap.NeutralProductMean947 XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticJointPlaneFloor947
open XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalSeam947 XuGap.MagneticSpin947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticMeasureBounds947

def neutralMean (f:MagCoord→Spin) (k:Fin 4) : ℂ := productMean magMeasure magMeasure (scalar f k)

/-- Each physical slot has the full neutral 4D mean-zero gradient
floor from the two actual Haar planes, not an abstract slice model. -/
theorem neutral_physical_slot_floor (f:MagCoord→Spin) (k:Fin 4)
    (hf:ContDiff ℝ 1 f) (hs:∀ i x,f (x+e i)=phase 0 0 i x • f x) :
    (2*Real.pi)^2*(∫ z,‖scalar f k z-neutralMean f k‖^2 ∂(magMeasure.prod magMeasure))≤
      (∫ z,(‖scalarPartial f 0 k z‖^2+‖scalarPartial f 1 k z‖^2) ∂(magMeasure.prod magMeasure))+
      (∫ z,(‖scalarPartial f 2 k z‖^2+‖scalarPartial f 3 k z‖^2) ∂(magMeasure.prod magMeasure)) := by
  letI := rectangle_probability
  have hd (i:Fin 4) := (continuous_product_memLp 2 (scalarPartial f i k)
      (scalarPartial_continuous f i k hf
        (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x))).integrable_norm_pow (by norm_num)
  obtain ⟨C,hC,hb⟩:=physical_scalar_bound 0 0 f k hf.continuous hs
  have hcont := scalar_continuous f k hf.continuous
    (fun x=>by simpa [phase] using hs 1 x) (fun x=>by simpa [phase] using hs 3 x)
  unfold neutralMean
  apply product_mean_floor magMeasure magMeasure (scalar f k) hcont.measurable C hb
    _ _ ((hd 0).add (hd 1)) ((hd 2).add (hd 3)) _ (sq_nonneg _)
  · apply Filter.Eventually.of_forall
    intro y
    let d := physicalLeftData 0 0 f k hf hs
    have hu : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.u (z,y)) := d.hu.comp (continuous_id.prodMk continuous_const)
    have hx : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.ux (z,y)) := d.hux.comp (continuous_id.prodMk continuous_const)
    have hy : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.uy (z,y)) := d.huy.comp (continuous_id.prodMk continuous_const)
    have h := neutral_rectangle_floor (fun z=>d.u (z,y)) (fun z=>d.ux (z,y)) (fun z=>d.uy (z,y))
      hu hx hy (fun x z=>by simpa using d.seam x z y) (fun x z=>d.xDeriv x z y) (fun x z=>d.yDeriv x z y)
    rw [←integral_add ((continuous_plane_memLp 2 _ hx).integrable_norm_pow (by norm_num))
      ((continuous_plane_memLp 2 _ hy).integrable_norm_pow (by norm_num))] at h
    exact h
  · apply Filter.Eventually.of_forall
    intro x
    let d := physicalRightData 0 0 f k hf hs
    have hu : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.u (z,x)) := d.hu.comp (continuous_id.prodMk continuous_const)
    have hx : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.ux (z,x)) := d.hux.comp (continuous_id.prodMk continuous_const)
    have hy : Continuous (fun z:MagneticJointPlaneFloor947.Rect=>d.uy (z,x)) := d.huy.comp (continuous_id.prodMk continuous_const)
    have h := neutral_rectangle_floor (fun z=>d.u (z,x)) (fun z=>d.ux (z,x)) (fun z=>d.uy (z,x))
      hu hx hy (fun y z=>by simpa using d.seam y z x) (fun y z=>d.xDeriv y z x) (fun y z=>d.yDeriv y z x)
    rw [←integral_add ((continuous_plane_memLp 2 _ hx).integrable_norm_pow (by norm_num))
      ((continuous_plane_memLp 2 _ hy).integrable_norm_pow (by norm_num))] at h
    exact h

end
end XuGap.MagneticNeutralPhysicalSlot947
#print axioms XuGap.MagneticNeutralPhysicalSlot947.neutral_physical_slot_floor
