import LocalBounds.EuclideanUnit
import LocalBounds.ShellRead
/-! The velocity is linear and the physical cutoff contributes
a derivative. Their two radius factors cancel exactly, before
taking matrix coefficients and without a limiting argument. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V]
    {R : RotationFields V} {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {L : shellReadings euAnnulus V I} {P : Separated I V} {move : I → I} {κ : ℂ}

def Compose.euRead (L : shellReadings euAnnulus V I) :
    shellReadings euFamilies V I := fun n => (L n).comp (euProfile n)

theorem Compose.eu_velocity_z (n : ℕ) (i : Fin 2) (j : euIndex) :
    euProfile n (euTests.ξ₁ i (euCutJet j)) = euUnitTests.ξ₁ i (euUnitCut j) := by
  change euProfile n (euTests.M i 0 • (euTestC (false,0) (euCutJet j)) +
    euTests.M i 1 • (euTestC (false,1) (euCutJet j))) = _
  rw [map_add,map_smul,map_smul,eu_profile_velocity,eu_profile_velocity]
  rfl

theorem Compose.eu_velocity_y (n : ℕ) (i : Fin 2) (j : euIndex) :
    euProfile n (euTests.ξ₂ i (euCutJet j)) = euUnitTests.ξ₂ i (euUnitCut j) := by
  change euProfile n (euTests.M i 0 • (euTestC (true,0) (euCutJet j)) +
    euTests.M i 1 • (euTestC (true,1) (euCutJet j))) = _
  rw [map_add,map_smul,map_smul,eu_profile_velocity,eu_profile_velocity]
  rfl

theorem Compose.eu_flux (R : RotationFields V) (L : shellReadings euAnnulus V I)
    (n : ℕ) : R.flux euTests (euRead L n) = R.flux euUnitTests (L n) := by
  simp only [RotationFields.flux,RotationFields.fluxRow,euRead,LinearMap.comp_apply,
    show euTests.pf = fun i => euCutJet (false,i) from rfl,
    show euTests.df = fun i => euCutJet (true,i) from rfl,eu_velocity_z,eu_velocity_y]
  rfl

theorem Compose.eu_stress (stress : stressRotation R euUnitTests A P L κ) :
    stressRotation R euTests A P (euRead L) κ := by
  intro O j
  filter_upwards [stress O j] with n hn
  rw [eu_flux,hn]

#print axioms XuGap.Compose.eu_velocity_z
#print axioms XuGap.Compose.eu_velocity_y
#print axioms XuGap.Compose.eu_flux
#print axioms XuGap.Compose.eu_stress
end XuGap
