import LocalBounds.SpinVolume
import LocalBounds.Quadratic

/-!
# Compact test covariance implies the two packet limits

The transformed packet is obtained by composing a single real test
function with the linear action. No radius or energy scale is changed.
The four vacuum identities are extended by real linearity.
-/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace XuGap
open Compose
open Continuum (Motion Fields Currents hookTests Packet)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.spinTestFunction (h : SL2) (f : Hook.S) : Hook.S :=
  Hook.mk (fun x => f.val (spinTest h x))
    ((show ContDiff ℝ ∞ f.val from (show ↥Hook.smooth from f).property).comp (spinTest h).contDiff)

theorem Compose.spin_test_compact (h : SL2) {f : Hook.S} (hf : HasCompactSupport f.val) :
    HasCompactSupport (spinTestFunction h f).val :=
  hf.comp_homeomorph (spinTest h).toHomeomorph

def Compose.spinPacket (h : SL2) (a : Packet) : Packet where
  p := {
    f := fun x => a.p.f (spinTest h x)
    cont := a.p.cont.comp (spinTest h).continuous
    supp := a.p.supp.comp_homeomorph (spinTest h).toHomeomorph
    pos := fun _ => a.p.pos _
    mass := (spin_integral h a.p.f).trans a.p.mass
    radius := a.p.radius
    shrink := a.p.shrink }
  smooth := a.smooth.comp (spinTest h).contDiff
  pos := a.pos

theorem Compose.spin_packet_kernel (h : SL2) (a : Packet) (n : ℕ) (x : D2.V) :
    (spinPacket h a).kernel n x = a.kernel n (spinTest h x) := by
  simp only [Packet.kernel,spinPacket,map_smul]

theorem Compose.spin_packet_probe (h : SL2) (a : Packet) (n : ℕ) :
    spinTestFunction h (a.probe hookTests n) = (spinPacket h a).probe hookTests n := by
  have inj : Function.Injective Hook.S.val := fun _ _ e => Subtype.ext e
  apply inj
  funext x
  change hookTests.val (a.probe hookTests n) (spinTest h x) =
    hookTests.val ((spinPacket h a).probe hookTests n) x
  rw [a.evaluates,(spinPacket h a).evaluates,spin_packet_kernel]

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Submodule ℂ H} {s : Continuum.Sector U} {m : Motion s}
    {φ : Fields m hookTests Λ}

theorem Compose.spin_axial_probe (C : Currents φ) (a : Packet)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i)) :
    ∀ h, ∃ b c : Packet, ∀ v n, T h (axialTest C (b.probe hookTests n) (spinTest h v)) =
      axialTest C (c.probe hookTests n) v := by
  intro h
  refine ⟨a,spinPacket h a,?_⟩
  intro v n
  have he (i : Fin 4) := field h (a.probe hookTests n) (a.valid hookTests n) i
  let R := (T h).toLinearEquiv.restrictScalars ℝ
  change R (axialTest C (a.probe hookTests n) (spinTest h v)) = _
  rw [← spin_packet_probe,← spacetime_sum v]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z : H => v i • z) (he i)

#print axioms XuGap.Compose.spin_test_compact
#print axioms XuGap.Compose.spin_packet_kernel
#print axioms XuGap.Compose.spin_packet_probe
#print axioms XuGap.Compose.spin_axial_probe
end XuGap
