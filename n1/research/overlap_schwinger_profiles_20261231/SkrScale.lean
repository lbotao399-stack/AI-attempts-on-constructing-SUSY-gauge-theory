import SkrEnd
import PmvTest

/-!
# Dilation of the integral lift and preservation of zero mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SmoothProfiles

open Recon PointProfiles
variable {κ : ℝ → Test} {r d : ℝ} {m : ℕ}
variable {w : Window} {f : Probe w} {g : Test}

def zoom (hr : 0 < r) : Test →L[ℂ] Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_pos.mpr hr).ne') : E4 ≃L[ℝ] E4)

theorem zoom_apply (hr : 0 < r) (h : Test) : zoom hr h = PointProfiles.dilate r h := by
  ext x
  change h (r⁻¹ • x) = _
  nth_rw 2 [← smul_inv_smul₀ hr.ne' x]
  rw [at_scale hr]

theorem zoom_plant (κ : ℝ → Test) (hr : 0 < r) (w : Window) (x : E4) :
    zoom hr (plant κ w x) = sample κ r (clock w x) (space x) := by
  rw [zoom_apply]
  ext y
  rw [← smul_inv_smul₀ hr.ne' y,at_scale hr,sample_scale _ hr]
  rfl

theorem scaled (h : Lift κ f g) (hr : 0 < r) (l : Test →L[ℂ] ℂ) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  l (PointProfiles.dilate r g) = ∫ x, f.f x * l (sample κ r (clock w x) (space x)) := by
  have a := h (l.comp (zoom hr))
  simp only [ContinuousLinearMap.comp_apply,zoom_plant,zoom_apply hr g] at a
  exact a

theorem zero_mass (hk : IsHeat κ) (h : Lift κ f g) (hr : 0 < r) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, PointProfiles.dilate r g x) = 0 := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have a := scaled h hr (SchwartzMap.integralCLM ℂ (volume : Measure E4) (V := ℂ))
  have q : (∫ x, f.f x) = 0 := f.mass
  simpa only [SchwartzMap.integralCLM_apply,sample_mass hk hr (clock_pos w _),
    integral_mul_const,q,zero_mul] using a

#print axioms SmoothProfiles.zoom
#print axioms SmoothProfiles.zoom_apply
#print axioms SmoothProfiles.zoom_plant
#print axioms SmoothProfiles.scaled
#print axioms SmoothProfiles.zero_mass
end SmoothProfiles
