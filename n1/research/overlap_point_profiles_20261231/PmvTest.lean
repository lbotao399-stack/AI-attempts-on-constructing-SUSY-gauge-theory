import PmvDilation
import HspShift

/-!
# Lift a Euclidean point by a single Schwartz profile at every lattice scale
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace PointProfiles

open Recon
variable {T : Theory} {κ : ℝ → Test}
variable {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

def sample (κ : ℝ → Test) (r t : ℝ) (x : E4) : Test :=
  shift (r • x) (dilate r (κ t))

theorem sample_scale (κ : ℝ → Test) {r : ℝ} (hr : 0 < r) (t : ℝ) (x y : E4) :
    sample κ r t x (r • y) = shift x (κ t) y := by
  rw [sample,shift_apply,← smul_sub,at_scale hr,shift_apply]

theorem sample_mass (hk : IsHeat κ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : E4) :
    letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
    (∫ y, sample κ r t x y) = fourth r := by
  letI : MeasurableSpace E4 := EuclideanSpace.instMeasurableSpaceReal (Fin 4)
  have z (g : Test) : (∫ y, g y) = PoincareRep.symbol g 0 := by
    simp [PoincareRep.symbol]
  have a := SectorMoments.heat_mass hk ht
  unfold SectorMoments.UnitMass at a
  rw [z,sample,shift,symbol_tr,scaled_symbol hr,smul_zero,← z,a]
  simp

theorem sample_field (b : Core T) (hk : IsHeat κ) (V : T.L) {v : T.U.smooth} (p : Fixed T v)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : E4) :
    (T.field V (sample κ r t x) v : T.H) =
      fourth r • (T.field V (shift (r • x) (κ (r*t))) v : T.H) := by
  have e := cone b hk V p (cone_symbol hk hr ht)
  rw [sample,← translate b.laws V p,e,← translate b.laws V p]
  simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul_of_tower]

#print axioms PointProfiles.sample
#print axioms PointProfiles.sample_scale
#print axioms PointProfiles.sample_mass
#print axioms PointProfiles.sample_field
end PointProfiles
