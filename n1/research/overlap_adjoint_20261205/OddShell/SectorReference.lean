import OddShell.OriginalInput
import OddShell.WardPacket

/-! The Lorentz and parity data refer to the very same chart as the collision and the stress packet. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

structure MeasuredSectorReference where
  spin : SpinKinematics Z.action
  lorentz : PointLorentz C spin
  parity : PointParity lorentz
  reference : OriginalReferenceInput parity
  cap : CapLift Z.action

theorem MeasuredSectorReference.apply_packet
    (s : MeasuredSectorReference C) (i : TripleIndex → ι)
    (Q : NativeE4SourcePacket C i) (norm : ActualNormalizedChart C 2 Q.E1.dagger) :
    (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.rightHook.currentCurl z) ∧
      OriginalE4OddShellBound851 C (F.leftHook.currentCurl z)) ∧
    OriginalD6PointDecay Z i ∧
    ∃ d : ℝ, 0 < d ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ j, Z.fields.susy.Q j Z.fields.vacuum = 0 ∧ Z.fields.susy.bar j Z.fields.vacuum = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨hv,a⟩ := s.reference.circles s.cap (detect_of_real_tests norm.real norm.all)
  exact Q.ward_gap C i s.parity norm s.cap hv a

#print axioms XuGap.NativeSchwartz.MeasuredSectorReference
#print axioms XuGap.NativeSchwartz.MeasuredSectorReference.apply_packet
end XuGap.NativeSchwartz
