import LocalBounds.PostRead
import LocalBounds.RotationRepresentation
import LocalBounds.Timelike

/-!
# Strict estimates for the two physical columns

Each occurrence refers to the same operator and its adjoint, then
projects onto the same timelike subspace. The four even products use
the fixed-radius estimate, with no improving estimate at the endpoint.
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

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Op H} {Ω : H} {X : ℝ → Op H}

def Compose.both (T : Op H) (Ω : H) (R : (ℝ → H) → Prop) (X : ℝ → Op H) : Prop :=
  R (fun e => T (X e Ω)) ∧ R (fun e => T (star (X e) Ω))

theorem Compose.pair_small {f : ℝ → ℝ}
    (h : both T Ω (fun w => w =o[lo] f) X) : (fun e => pair T Ω (X e)) =o[lo] f := by
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [h.1.bound hc,h.2.bound hc] with e a b
  change max ‖T (X e Ω)‖ ‖InnerProductSpace.toDual ℂ H (T (star (X e) Ω))‖ ≤ c * ‖f e‖
  rw [LinearIsometryEquiv.norm_map]
  exact max_le a b

theorem Compose.even_pair (h : both T Ω (Timelike.EvenRead SU2 2) X) :
    (fun e => pair T Ω (X e)) =o[lo] (fun e => e^3) := by
  obtain ⟨ν,hν,h₁,h₂⟩ := rotation_haar
  exact pair_small ⟨h.1.two ν,h.2.two ν⟩

theorem Compose.high_pair (h : both T Ω (Timelike.HighRead SU2) X) :
    (fun e => pair T Ω (X e)) =o[lo] (fun e => e^2 * √e) := by
  obtain ⟨ν,hν,h₁,h₂⟩ := rotation_haar
  exact pair_small ⟨h.1.strict ν,h.2.strict ν⟩

theorem Compose.fixed_radius {P : Products (Op H)}
    (h : ∀ r : ℝ, 1 ≤ r →
      both T Ω (Timelike.EvenRead SU2 2) (P.bs r) ∧
      both T Ω (Timelike.EvenRead SU2 2) (P.sb r) ∧
      both T Ω (Timelike.EvenRead SU2 2) (P.ea r) ∧
      both T Ω (Timelike.EvenRead SU2 2) (P.ae r)) :
    (postProducts (pair T Ω) P).Vacuum := by
  intro r hr
  obtain ⟨a,b,c,d⟩ := h r hr
  exact ⟨(even_pair a).const_smul_left _,(even_pair b).const_smul_left _,
    (even_pair c).const_smul_left _,(even_pair d).const_smul_left _⟩

#print axioms XuGap.Compose.pair_small
#print axioms XuGap.Compose.even_pair
#print axioms XuGap.Compose.high_pair
#print axioms XuGap.Compose.fixed_radius
end XuGap
