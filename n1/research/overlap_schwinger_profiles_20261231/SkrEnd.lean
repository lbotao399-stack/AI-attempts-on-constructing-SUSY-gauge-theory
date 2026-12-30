import SkrPlant
import Recon.Proof.FamilyIntegral

/-!
# Integrate the kernel family in the Schwartz topology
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

theorem lifts : LiftClaim := by
  intro κ hk w f
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have c : Continuous fun x => f.f x • plant κ w x := f.f.continuous.smul (hk.2 w)
  obtain ⟨g,_,h⟩ := Recon.Family.exists_integral (μ := (volume : Measure E4)) _ c fun k n =>
    (((schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm (k,n)).comp c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro f.compact fun x hx => by
        simp [image_eq_zero_of_nmem_tsupport hx])
  refine ⟨g,fun l => ?_⟩
  rw [← h]
  simp only [map_smul,smul_eq_mul]

#print axioms SmoothProfiles.lifts
end SmoothProfiles
