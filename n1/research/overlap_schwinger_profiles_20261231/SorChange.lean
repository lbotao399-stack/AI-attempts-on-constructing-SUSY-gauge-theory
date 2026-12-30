import SorClaim
import LatticeDag.Bounds

/-!
# The four-dimensional Jacobian and time reflection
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
variable {r d : ℝ} {w : Window} {m : ℕ}

theorem reflected_coordinate (x : E4) : BoundsSplit.flip 0 x = FieldNodes.flip x := by
  ext μ
  rw [BoundsSplit.flip_apply]
  by_cases h : μ = 0
  · subst μ
    simp [flip_zero]
  simp [h,FieldNodes.flip,e0,Ne.symm h]

theorem flip_integral (F : E4 → ℂ) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, F (FieldNodes.flip x)) = ∫ x, F x := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  simp only [← reflected_coordinate]
  exact (BoundsSplit.flip 0).measurePreserving.integral_comp
    (BoundsSplit.flip 0).toHomeomorph.measurableEmbedding F

theorem forward_integral (hr : 0 < r) (d : ℝ) (F : E4 → ℂ) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, F x) = ∫ x, ((r^4 : ℝ) : ℂ) * F (r • (x + d • e0)) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have t := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E4)
    (fun x => F (r • x)) hr.le
  have k : Module.finrank ℝ E4 = 4 := by simp
  simp only [smul_inv_smul₀ hr.ne',k,Complex.real_smul] at t
  rw [integral_const_mul,integral_add_right_eq_self (fun x => F (r • x)) (d • e0)]
  exact t

theorem reflected_integral (hr : 0 < r) (d : ℝ) (F : E4 → ℂ) :
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  (∫ x, F x) = ∫ x, ((r^4 : ℝ) : ℂ) * F (r • (FieldNodes.flip x + d • e0)) := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  rw [forward_integral hr d F]
  exact (flip_integral (fun x => ((r^4 : ℝ) : ℂ) * F (r • (x + d • e0)))).symm

#print axioms SmoothProfiles.reflected_coordinate
#print axioms SmoothProfiles.flip_integral
#print axioms SmoothProfiles.forward_integral
#print axioms SmoothProfiles.reflected_integral
end SmoothProfiles
