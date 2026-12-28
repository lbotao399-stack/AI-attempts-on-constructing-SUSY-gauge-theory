import LocalBounds.EuclideanTests
/-! Restrict the unscaled profiles themselves to smooth tests in
the fixed annulus. The physical probe never needs a value on a
function meeting the central insertion, even at unit scale. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euUnitD (i : euIndex) : Module.End ℂ euAnnulus :=
  (euPartial i).restrict (fun _ h => eu_partial_annulus i h)

def Compose.euUnitC (i : euIndex) : Module.End ℂ euAnnulus :=
  (LinearMap.mul ℂ euTest (euCoordinate i)).restrict (fun _ h => eu_annulus_mul _ h)

def Compose.euUnitCut (i : euIndex) : euAnnulus :=
  ⟨euPartial i euCutoff,eu_cutoff_shell i⟩

theorem Compose.eu_unit_commute (i j : euIndex) (h : euAnnulus) :
    euUnitD i (euUnitC j h) = euUnitC j (euUnitD i h) + if i = j then h else 0 := by
  apply Subtype.ext
  change euPartial i (euCoordinate j * h.val) = euCoordinate j * euPartial i h.val + _
  rw [eu_partial_multiply]
  split <;> rfl

theorem Compose.eu_unit_cross (i j : euIndex) :
    euUnitD i (euUnitCut j) = euUnitD j (euUnitCut i) :=
  Subtype.ext (eu_partial_commute i j euCutoff)

def Compose.euUnitTests : RotationTests euAnnulus :=
  euRotationData euUnitD euUnitC euUnitCut eu_unit_commute eu_unit_cross

def Compose.euProfile (n : ℕ) : euFamilies →ₗ[ℂ] euAnnulus :=
  (euSample n).codRestrict euAnnulus (eu_sample_annulus n)

theorem Compose.eu_profile_diff (n : ℕ) (i : euIndex) (h : euFamilies) :
    euProfile n (euTestD i h) = (euRadius n:ℂ)⁻¹ • euUnitD i (euProfile n h) := rfl

theorem Compose.eu_profile_times (n : ℕ) (i : euIndex) (h : euFamilies) :
    euProfile n (euTestC i h) = (euRadius n:ℂ) • euUnitC i (euProfile n h) := rfl

theorem Compose.eu_profile_cut (n : ℕ) (i : euIndex) :
    euProfile n (euCutJet i) = (euRadius n:ℂ)⁻¹ • euUnitCut i :=
  Subtype.ext (eu_sample_cut i n)

theorem Compose.eu_profile_velocity (n : ℕ) (i j : euIndex) :
    euProfile n (euTestC i (euCutJet j)) = euUnitC i (euUnitCut j) := by
  rw [eu_profile_times,eu_profile_cut,map_smul,smul_inv_smul₀ (eu_scale_ne n)]

#print axioms XuGap.Compose.eu_unit_commute
#print axioms XuGap.Compose.eu_unit_cross
#print axioms XuGap.Compose.eu_profile_diff
#print axioms XuGap.Compose.eu_profile_times
#print axioms XuGap.Compose.eu_profile_cut
#print axioms XuGap.Compose.eu_profile_velocity
end XuGap
