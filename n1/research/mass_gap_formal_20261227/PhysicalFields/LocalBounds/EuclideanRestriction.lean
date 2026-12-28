import LocalBounds.EuclideanRegular
import LocalBounds.EuclideanParts
/-! Restriction of the test system to the regular submodule.
The rotations and the two Ward identities refer to exactly
the same shell fields and observables as before restriction. -/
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

private def shell_group {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) : AddCommGroup S := inferInstance

def Compose.euRegularGroup : AddCommGroup euRegular :=
  shell_group (E:=↥euFamilies) euRegular

attribute [local instance] euRegularGroup

def Compose.euShellD (i : euIndex) : Module.End ℂ euRegular :=
  (euTestD i).restrict (fun _ h => eu_regular_diff i h)

def Compose.euShellC (i : euIndex) : Module.End ℂ euRegular :=
  (euTestC i).restrict (fun _ h => eu_regular_times i h)

def Compose.euShellCut (i : euIndex) : euRegular :=
  ⟨euCutJet i,eu_regular_cut i⟩

theorem Compose.eu_shell_commute (i j : euIndex) (h : euRegular) :
    euShellD i (euShellC j h) = euShellC j (euShellD i h) + if i = j then h else 0 := by
  apply Subtype.ext
  change euTestD i (euTestC j h.val) = euTestC j (euTestD i h.val) + _
  rw [eu_test_commute]
  split <;> rfl

theorem Compose.eu_shell_cross (i j : euIndex) :
    euShellD i (euShellCut j) = euShellD j (euShellCut i) :=
  Subtype.ext (eu_test_cross i j)

def Compose.euShellTests : RotationTests euRegular :=
  euRotationData euShellD euShellC euShellCut eu_shell_commute eu_shell_cross

def Compose.euShellRead (L : shellReadings euAnnulus V I) :
    shellReadings euRegular V I := fun n => (euRead L n).comp euRegular.subtype

theorem Compose.eu_shell_parts (parts : euParts R L) :
    shellByParts R euShellTests (euShellRead L) :=
  fun i h x O j => eu_parts parts i h.val x O j

theorem Compose.eu_shell_ward {Γ : Module.End ℂ V} (ward : pairWard R Γ move L) :
    pairWard R Γ move (euShellRead L) :=
  fun h x O j => eu_ward ward h.val x O j

theorem Compose.eu_shell_stress (stress : stressRotation R euUnitTests A P L κ) :
    stressRotation R euShellTests A P (euShellRead L) κ :=
  fun O j => eu_stress stress O j

#print axioms XuGap.Compose.eu_shell_commute
#print axioms XuGap.Compose.eu_shell_cross
#print axioms XuGap.Compose.eu_shell_parts
#print axioms XuGap.Compose.eu_shell_ward
#print axioms XuGap.Compose.eu_shell_stress
end XuGap
