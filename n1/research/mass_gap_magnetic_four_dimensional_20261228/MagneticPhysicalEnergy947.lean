import XuGap.MagneticDiracGreen947
import XuGap.MagneticDiracIntegralEnergy947
namespace XuGap.MagneticPhysicalEnergy947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947
open XuGap.MagneticDiracAnticommutator947 XuGap.MagneticPhysicalSeam947
open XuGap.MagneticCoverDescent947 XuGap.MagneticCoverCov947 XuGap.MagneticDiracGreen947
open XuGap.MagneticDiracIntegralEnergy947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

/-- Exact full positive-flux four-dimensional Dirac energy on actual
physical cover sections. The mixed integrated terms cancel by genuine
coordinate Green and pointwise CAR, not by a pointwise energy split or
a postulated joint graph domain. -/
theorem physical_dirac_energy (m n:ℕ) (u:MagCoord→Spin)
    (hu:ContDiff ℝ 2 u) (hs:∀ k x,u (x+e k)=phase m n k x • u x) :
    (∫ z,‖descend (D m n 0 1 u) z+descend (D m n 2 3 u) z‖^2 ∂(magMeasure.prod magMeasure)) =
      (∫ z,‖descend (D m n 0 1 u) z‖^2 ∂(magMeasure.prod magMeasure))+
      (∫ z,‖descend (D m n 2 3 u) z‖^2 ∂(magMeasure.prod magMeasure)) := by
  letI := magMeasure_finite
  let u1 := D m n 0 1 u
  let u2 := D m n 2 3 u
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hud := hu.differentiable (by norm_num)
  have h1 : ∀ x,u (x+e 1)=u x := by intro x; simpa [phase] using hs 1 x
  have h3 : ∀ x,u (x+e 3)=u x := by intro x; simpa [phase] using hs 3 x
  have hu1 := D_contDiff_one m n 0 1 u hu
  have hu2 := D_contDiff_one m n 2 3 u hu
  have h11 : ∀ x,u1 (x+e 1)=u1 x := D_periodic_y m n 0 1 1 (Or.inl rfl) u hud h1
  have h13 : ∀ x,u1 (x+e 3)=u1 x := D_periodic_y m n 0 1 3 (Or.inr rfl) u hud h3
  have h21 : ∀ x,u2 (x+e 1)=u2 x := D_periodic_y m n 2 3 1 (Or.inl rfl) u hud h1
  have h23 : ∀ x,u2 (x+e 3)=u2 x := D_periodic_y m n 2 3 3 (Or.inr rfl) u hud h3
  have h12s : ∀ x,u1 (x+e 2)=phase m n 2 x • u1 x :=
    physical_D_cross_seam m n u 0 1 2 (by unfold crossPlane; decide) (by unfold crossPlane; decide) hud hs
  have h20s : ∀ x,u2 (x+e 0)=phase m n 0 x • u2 x :=
    physical_D_cross_seam m n u 2 3 0 (by unfold crossPlane; decide) (by unfold crossPlane; decide) hud hs
  have hU := descend_continuous u hu.continuous h1 h3
  have hU1 := descend_continuous u1 hu1.continuous h11 h13
  have hU2 := descend_continuous u2 hu2.continuous h21 h23
  have hU12 := descend_D_continuous m n 0 1 u2 hu2 h21 h23
  have hU21 := descend_D_continuous m n 2 3 u1 hu1 h11 h13
  have hG12 := cover_D_green m n 0 1 u u2 hu' hu2 h1 h3 h21 h23
    (fun _=>hs 0) (fun _=>h20s) (fun _=>hs 2) (fun h=>((by decide : ¬((0:Fin 4)=2∨(1:Fin 4)=2)) h).elim)
  have hG21 := cover_D_green m n 2 3 u u1 hu' hu1 h1 h3 h11 h13
    (fun _=>hs 0) (fun h=>((by decide : ¬((2:Fin 4)=0∨(3:Fin 4)=0)) h).elim) (fun _=>hs 2) (fun _=>h12s)
  have hL12 : Integrable (fun z=>⟪descend u1 z,descend u2 z⟫_ℂ) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (hU1.inner hU2)).integrable (by norm_num)
  have hL21 : Integrable (fun z=>⟪descend u2 z,descend u1 z⟫_ℂ) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (hU2.inner hU1)).integrable (by norm_num)
  have hM12 : Integrable (fun z=>⟪descend u z,descend (D m n 0 1 u2) z⟫_ℂ) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (hU.inner hU12)).integrable (by norm_num)
  have hM21 : Integrable (fun z=>⟪descend u z,descend (D m n 2 3 u1) z⟫_ℂ) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 1 _ (hU.inner hU21)).integrable (by norm_num)
  have hE1 := (continuous_product_memLp 2 _ hU1).integrable_norm_pow (by norm_num)
  have hE2 := (continuous_product_memLp 2 _ hU2).integrable_norm_pow (by norm_num)
  exact dirac_integrated_cross_energy (magMeasure.prod magMeasure)
    (descend u) (descend u1) (descend u2) (descend (D m n 0 1 u2)) (descend (D m n 2 3 u1))
    hL12 hL21 hM12 hM21 hG12 hG21
    (fun z=>by exact physical_D_cross_anticommute m n u hu _) hE1 hE2

end
end XuGap.MagneticPhysicalEnergy947
#print axioms XuGap.MagneticPhysicalEnergy947.physical_dirac_energy
