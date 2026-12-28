import ScalarShift
import LocalBounds.TensorExpansion

/-!
# All derivative data survive a change of the auxiliary scalar coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient Spectral
open Continuum (Ops)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
open Continuum (Sector Motion Generators PointFamily Charges hookTests Packet)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] UniformGradient.Op H}

local notation "lo" => 𝓝[>] (0:ℝ)
variable {Ω A B I Y E T W J O : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    {D₀ : AngularExpansion Ω A B} {P : Separated I Y} {S : DottedSpin Y Z}
    {R₀ : RotationFields Y} {A' : RotationTests T} {φ : T →ₗ[ℂ] Y →ₗ[ℂ] W}
    {K : Momentum → UnitGradient D₀ S P E} {fp : FinitePart}
    {u : Fin 2 → ℂ} {L : PointBoost R₀.q} {shell : RotationShell R₀ A' φ J}


omit [CompleteSpace E] in
theorem tensor_shift (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    {x : ℕ → ℝ → physicalSite q z w}
    {cut : Momentum → ℝ → E →L[ℂ] UniformGradient.Op H} {X Y₁ : E} {ξ : ℂ}
    (h : tensorExpansion spin T W J O K fp cut ξ z w x X Y₁) (η : ℂ) :
    tensorExpansion spin T W J O K fp cut η z w x X Y₁ := by
  obtain ⟨R₀,A',φ,u,L,shell,d,C,G,U,B₀,j,out,_,rest⟩ := h
  exact ⟨R₀,A',φ,u,L,shell,d,shift_collision C η,G,U,B₀,j,out,rfl,rest⟩

#print axioms XuGap.EnergyUnits.tensor_shift
end EnergyUnits
end XuGap
