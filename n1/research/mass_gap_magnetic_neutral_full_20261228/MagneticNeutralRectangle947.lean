import XuGap.MagneticNeutralInterval947
import XuGap.NeutralProductMean947
import XuGap.MagneticMeasureBounds947
import XuGap.MagneticSmoothResidueGraph947
namespace XuGap.MagneticNeutralRectangle947
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open XuGap.NativeGridHaar947 XuGap.MagneticNeutralCircle947 XuGap.MagneticNeutralInterval947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticMeasureBounds947 XuGap.NeutralProductMean947
open XuGap.MagneticSmoothResidueGraph947

theorem interval_probability : IsProbabilityMeasure intervalMeasure := by
  constructor
  unfold intervalMeasure
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ico]
  norm_num

theorem rectangle_probability : IsProbabilityMeasure magMeasure := by
  letI := interval_probability
  change IsProbabilityMeasure (intervalMeasure.prod AddCircle.haarAddCircle)
  infer_instance

/-- Real periodic x and Haar y coordinates of the actual neutral plane.
No Fourier completeness in the product is assumed: both exact slice
Floors and genuine conditional means are used. -/
theorem neutral_rectangle_floor (u ux uy:Rect→ℂ)
    (hu:Continuous u) (hux:Continuous ux) (huy:Continuous uy)
    (hs:∀ x y,u (x+1,y)=u (x,y))
    (hdx:∀ x y,HasDerivAt (fun t:ℝ=>u (t,y)) (ux (x,y)) x)
    (hdy:∀ (x y:ℝ),HasDerivAt (fun t:ℝ=>u (x,(t:UnitAddCircle))) (uy (x,(y:UnitAddCircle))) y):
    (2*Real.pi)^2*(∫ z,‖u z-productMean intervalMeasure AddCircle.haarAddCircle u‖^2 ∂magMeasure)≤
      (∫ z,‖ux z‖^2 ∂magMeasure)+(∫ z,‖uy z‖^2 ∂magMeasure) := by
  letI := interval_probability
  obtain ⟨C,hC,hb⟩:=plane_periodic_norm_bound u hu (fun x y=>congrArg norm (hs x y))
  have hxs : ∀ x y,ux (x+1,y)=ux (x,y) := by
    intro x y
    have h1:=((hdx (x+1) y).comp_add_const x 1).deriv
    have h2:deriv (fun t:ℝ=>u (t,y)) x=ux (x,y):=(hdx x y).deriv
    rw [←h1,←h2]
    congr 1
    funext t
    exact hs t y
  have h := product_mean_floor intervalMeasure AddCircle.haarAddCircle u hu.measurable C hb
    (fun z=>‖ux z‖^2) (fun z=>‖uy z‖^2)
    ((continuous_plane_memLp 2 ux hux).integrable_norm_pow (by norm_num))
    ((continuous_plane_memLp 2 uy huy).integrable_norm_pow (by norm_num))
    ((2*Real.pi)^2) (sq_nonneg _) ?_ ?_
  · exact h
  · apply Filter.Eventually.of_forall
    intro y
    exact neutral_interval_floor (fun x=>u (x,y)) (fun x=>ux (x,y))
      (hu.comp (continuous_id.prodMk continuous_const)) (hux.comp (continuous_id.prodMk continuous_const))
      (fun x=>hs x y) (fun x=>hxs x y) (fun x=>hdx x y)
  · apply Filter.Eventually.of_forall
    intro x
    exact neutral_circle_floor (fun y=>u (x,y)) (fun y=>uy (x,y))
      (hu.comp (continuous_const.prodMk continuous_id)) (huy.comp (continuous_const.prodMk continuous_id))
      (hdy x)

end
end XuGap.MagneticNeutralRectangle947
#print axioms XuGap.MagneticNeutralRectangle947.interval_probability
#print axioms XuGap.MagneticNeutralRectangle947.rectangle_probability
#print axioms XuGap.MagneticNeutralRectangle947.neutral_rectangle_floor
