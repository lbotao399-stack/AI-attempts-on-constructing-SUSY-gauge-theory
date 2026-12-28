import XuGap.MagneticProjectedKernel947
import XuGap.MagneticMeasureBounds947
namespace XuGap.MagneticRealPlaneFloor947
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.MagneticSectionHilbert947 XuGap.MagneticGroundProjection947
open XuGap.MagneticProjectedPlane947 XuGap.MagneticProjectedKernel947 XuGap.MagneticProductFrame947
open XuGap.MagneticKernelProjection947 XuGap.MagneticTwoPlaneGap947 XuGap.MagneticCovariantFourier947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticMeasureBounds947

abbrev Rect := ℝ×UnitAddCircle

def planeFloor (m:ℕ) : ℝ := 2*(2*Real.pi*(m:ℝ))

private theorem real_floor_of_ENN {A B:Rect→ℂ} (hA:Continuous A) (hB:Continuous B) (g:ℝ) (hg:0≤g)
    (h : ENNReal.ofReal g*(∫⁻ z,ENNReal.ofReal (‖A z‖^2) ∂magMeasure) ≤
      ∫⁻ z,ENNReal.ofReal (‖B z‖^2) ∂magMeasure) :
    g*(∫ z,‖A z‖^2 ∂magMeasure) ≤ ∫ z,‖B z‖^2 ∂magMeasure := by
  have hAi := (continuous_plane_memLp 2 A hA).integrable_norm_pow (by norm_num)
  have hBi := (continuous_plane_memLp 2 B hB).integrable_norm_pow (by norm_num)
  change Integrable (fun z=>‖A z‖^2) magMeasure at hAi
  change Integrable (fun z=>‖B z‖^2) magMeasure at hBi
  rw [←ofReal_integral_eq_lintegral_ofReal hAi (Filter.Eventually.of_forall (fun z=>sq_nonneg ‖A z‖)),
    ←ofReal_integral_eq_lintegral_ofReal hBi (Filter.Eventually.of_forall (fun z=>sq_nonneg ‖B z‖)),
    ←ENNReal.ofReal_mul hg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun z=>sq_nonneg ‖B z‖))).mp h

theorem firstOrder_continuous (m:ℕ) (s:ℝ) (u ux uy:Rect→ℂ)
    (hu:Continuous u) (hux:Continuous ux) (huy:Continuous uy) :
    Continuous (fun z:Rect=>firstOrder m s (fun x y=>u (x,y)) (fun x y=>ux (x,y))
      (fun x y=>uy (x,y)) z.1 z.2) := by
  unfold firstOrder covY
  exact (continuous_const.mul hux).add
    (continuous_const.mul (huy.sub ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul hu)))

/-- Physical positive occupancy floor as real cell energy, with the
same normalized integral kernel used in the actual four-dimensional
product projection. -/
theorem positive_plane_real_floor (m:ℕ) (hm:0 < m) (v:sectionSpace m) (ux uy:Rect→ℂ)
    (hux:Continuous ux) (huy:Continuous uy)
    (hxd:∀ x y,HasDerivAt (fun t:ℝ=>v.1 (t,y)) (ux (x,y)) x)
    (hyd:∀ x y:ℝ,HasDerivAt (fun t:ℝ=>v.1 (x,(t:UnitAddCircle))) (uy (x,(y:UnitAddCircle))) y) :
    planeFloor m*(∫ z,‖v.1 z-kernelProj magMeasure (φ m hm) v.1 z‖^2 ∂magMeasure) ≤
      ∫ z,‖firstOrder m 1 (fun x y=>v.1 (x,y)) (fun x y=>ux (x,y))
        (fun x y=>uy (x,y)) z.1 z.2‖^2 ∂magMeasure := by
  have h := projected_plane_floor m hm v (fun x y=>ux (x,y)) (fun x y=>uy (x,y)) hux huy hxd hyd
  simp_rw [projected_kernel_eq m hm v]
  exact real_floor_of_ENN (v.2.1.sub (projectU_continuous m hm v))
    (firstOrder_continuous m 1 v.1 ux uy v.2.1 hux huy) _ (by unfold planeFloor; positivity) h

/-- Negative occupancy is the adjoint oscillator: no ground projection
or orthogonality hypothesis is introduced. -/
theorem negative_plane_real_floor (m:ℕ) (hm:0 < m) (v:sectionSpace m) (ux uy:Rect→ℂ)
    (hux:Continuous ux) (huy:Continuous uy)
    (hxd:∀ x y,HasDerivAt (fun t:ℝ=>v.1 (t,y)) (ux (x,y)) x)
    (hyd:∀ x y:ℝ,HasDerivAt (fun t:ℝ=>v.1 (x,(t:UnitAddCircle))) (uy (x,(y:UnitAddCircle))) y) :
    planeFloor m*(∫ z,‖v.1 z‖^2 ∂magMeasure) ≤
      ∫ z,‖firstOrder m (-1) (fun x y=>v.1 (x,y)) (fun x y=>ux (x,y))
        (fun x y=>uy (x,y)) z.1 z.2‖^2 ∂magMeasure := by
  have h := physical_twoPlane_floor m hm (-1) (Or.inr rfl) (fun x y=>v.1 (x,y))
    (fun x y=>ux (x,y)) (fun x y=>uy (x,y)) v.2.1 hux huy hxd hyd v.2.2
    (fun h=>by norm_num at h)
  exact real_floor_of_ENN v.2.1 (firstOrder_continuous m (-1) v.1 ux uy v.2.1 hux huy)
    _ (by unfold planeFloor; positivity) h

end
end XuGap.MagneticRealPlaneFloor947
#print axioms XuGap.MagneticRealPlaneFloor947.firstOrder_continuous
#print axioms XuGap.MagneticRealPlaneFloor947.positive_plane_real_floor
#print axioms XuGap.MagneticRealPlaneFloor947.negative_plane_real_floor
