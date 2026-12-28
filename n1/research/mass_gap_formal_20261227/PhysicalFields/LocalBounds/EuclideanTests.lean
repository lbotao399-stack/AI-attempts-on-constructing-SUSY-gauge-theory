import LocalBounds.EuclideanFamilies
/-! Realize the rotation tests with velocity diag(1/2,-1/2).
Only the derivatives of the cutoff enter the shell families.
The underlying cutoff need not vanish at the central point. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euRotationData {U : Type} [AddCommGroup U] [Module ℂ U]
    (D C : euIndex → Module.End ℂ U) (cut : euIndex → U)
    (law : ∀ i j f, D i (C j f) = C j (D i f) + if i = j then f else 0)
    (symm : ∀ i j, D i (cut j) = D j (cut i)) : RotationTests U where
  p i := D (false,i)
  d i := D (true,i)
  z i := C (false,i)
  y i := C (true,i)
  pz i j f := by simpa using law (false,i) (false,j) f
  py i j f := by simpa using law (false,i) (true,j) f
  dy i j f := by simpa using law (true,i) (true,j) f
  dz i j f := by simpa using law (true,i) (false,j) f
  pf i := cut (false,i)
  df i := cut (true,i)
  pp := symm _ _
  dd := symm _ _
  pd i j := symm _ _
  M i j := if i = j then leftHalf i else 0
  traceless := by norm_num [leftHalf]

def Compose.euBaseTests : RotationTests euTest :=
  euRotationData euPartial (fun i => LinearMap.mul ℂ euTest (euCoordinate i))
    (fun i => euPartial i euCutoff) eu_partial_multiply
    (fun i j => eu_partial_commute i j euCutoff)

def Compose.euTestD (i : euIndex) : Module.End ℂ euFamilies :=
  (euDiff i).restrict (fun _ h => eu_diff_mem i h)

def Compose.euTestC (i : euIndex) : Module.End ℂ euFamilies :=
  (euTimes i).restrict (fun _ h => eu_times_mem i h)

def Compose.euCutJet (i : euIndex) : euFamilies :=
  ⟨euSeed 0 (euPartial i euCutoff),eu_string_mem 0 (eu_cutoff_shell i) []⟩

theorem Compose.eu_test_commute (i j : euIndex) (h : euFamilies) :
    euTestD i (euTestC j h) = euTestC j (euTestD i h) + if i = j then h else 0 := by
  apply Subtype.ext
  change euDiff i (euTimes j h.val) = euTimes j (euDiff i h.val) + _
  rw [eu_diff_times]
  split <;> rfl

theorem Compose.eu_test_cross (i j : euIndex) :
    euTestD i (euCutJet j) = euTestD j (euCutJet i) := by
  apply Subtype.ext
  funext n
  change euDiff i (euSeed 0 (euPartial j euCutoff)) n =
    euDiff j (euSeed 0 (euPartial i euCutoff)) n
  simp only [eu_diff_value,euSeed,map_smul,eu_partial_commute i j]

def Compose.euTests : RotationTests euFamilies :=
  euRotationData euTestD euTestC euCutJet eu_test_commute eu_test_cross

def Compose.euSample (n : ℕ) : euFamilies →ₗ[ℂ] euTest :=
  (LinearMap.proj n).comp euFamilies.subtype

theorem Compose.eu_sample_d (i : euIndex) (h : euFamilies) (n : ℕ) :
    euSample n (euTestD i h) = (euRadius n:ℂ)⁻¹ • euPartial i (euSample n h) := rfl

theorem Compose.eu_sample_c (i : euIndex) (h : euFamilies) (n : ℕ) :
    euSample n (euTestC i h) = (euRadius n:ℂ) • (euCoordinate i * euSample n h) := rfl

theorem Compose.eu_sample_cut (i : euIndex) (n : ℕ) :
    euSample n (euCutJet i) = (euRadius n:ℂ)⁻¹ • euPartial i euCutoff := by
  change euSeed _ _ _ = _
  simp [euSeed]

theorem Compose.eu_sample_physical (n : ℕ) (i : euIndex) :
    euZoom n (euSample n (euCutJet i)) = euPartial i (euZoom n euCutoff) :=
  eu_diff_seed i n

theorem Compose.eu_sample_annulus (n : ℕ) (h : euFamilies) :
    euSample n h ∈ euAnnulus := eu_family_annulus h.property n

#print axioms XuGap.Compose.eu_test_commute
#print axioms XuGap.Compose.eu_test_cross
#print axioms XuGap.Compose.eu_sample_d
#print axioms XuGap.Compose.eu_sample_c
#print axioms XuGap.Compose.eu_sample_cut
#print axioms XuGap.Compose.eu_sample_physical
#print axioms XuGap.Compose.eu_sample_annulus
end XuGap
