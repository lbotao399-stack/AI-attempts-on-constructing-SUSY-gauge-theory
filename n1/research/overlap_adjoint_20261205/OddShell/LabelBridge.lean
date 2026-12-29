import OddShell.SectorReference

/-! Keep labels tied to the common equivalence when eliminating the tagged E4 packet. -/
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

def bothOriginalWindows (C : MultipletChart Z F) : Prop :=
  (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.rightHook.currentCurl z) ∧
      OriginalE4OddShellBound851 C (F.leftHook.currentCurl z))

theorem MeasuredSectorReference.apply_labels
    (s : MeasuredSectorReference C) {D : Type} (m : D → Prop)
    (labels : D → TripleIndex → ι)
    (h : ∃ e, m e ∧ ∃ Q : NativeE4SourcePacket C (labels e),
       ActualNormalizedChart C 2 Q.E1.dagger) :
    bothOriginalWindows C ∧
    (∃ e, m e ∧ OriginalD6PointDecay Z (labels e)) ∧
    ∃ d : ℝ, 0 < d ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ j, Z.fields.susy.Q j Z.fields.vacuum = 0 ∧ Z.fields.susy.bar j Z.fields.vacuum = 0) ∧
      J.HP d = 0 ∧
      (∀ v : H, J.cut d v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut d).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ d^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨e,he,Q,norm⟩ := h
  obtain ⟨raw,h5,gap⟩ := MeasuredSectorReference.apply_packet C s (labels e) Q norm
  exact ⟨raw,⟨e,he,h5⟩,gap⟩

#print axioms XuGap.NativeSchwartz.bothOriginalWindows
#print axioms XuGap.NativeSchwartz.MeasuredSectorReference.apply_labels
end XuGap.NativeSchwartz
