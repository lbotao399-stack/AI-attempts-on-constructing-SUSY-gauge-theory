import LocalBounds.RayDerivative

/-!
# The physical Pauli frame and the phased dotted variation

The probe is already normalized to time component one. Its
conjugate-perpendicular companion therefore gives determinant one.
The charge inserted below is the second dotted component.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

theorem Compose.companion {L : Finset Chart} (p : Probe L) :
    det p.spinor (perp p.spinor) = 1 := by
  have e : det p.spinor (perp p.spinor) = ray p.spinor (UniformGradient.axis 0) := by
    simp [det,perp,ray,symbol,bar,UniformGradient.axis,EuclideanSpace.single_apply]
    ring
  have h := real_pairing p.spinor (UniformGradient.axis 0)
  rw [e,h]
  simp [UniformGradient.axis,EuclideanSpace.single_apply,p.normalized.1]

def Compose.dottedWeights (z : Z) (i : Fin 2) : ℂ :=
  components (perp z) i * descentPhase

def Compose.dottedField (q : Charges g φ) (z : Z) : Ops D :=
  ∑ i, components (perp z) i • (q.Q i).dagger

def Compose.generatorField (g : Generators m) (x : Spacetime) : Ops D :=
  ∑ i, (x i : ℂ) • g.π i

theorem Compose.weighted_commutator {ι O Y : Type*} [Fintype ι]
    [Ring O] [Algebra ℂ O] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : O →ₗ[ℂ] Y) (X : O) (R : ι → O) (c : ι → ℂ) (phase : ℂ) :
    L (phase • gradedAction (∑ i, c i • R i) false X) =
      ∑ i, (c i * phase) • L (R i * X - X * R i) := by
  rw [gradedAction_even,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
    map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,map_smul,smul_smul,mul_comm phase]

#print axioms XuGap.Compose.companion
#print axioms XuGap.Compose.weighted_commutator
end XuGap
