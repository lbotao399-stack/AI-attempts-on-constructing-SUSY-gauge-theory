import D4Bridge.MeasuredOddDecay

/-! Keep the original E1 indices, ordinary charges and the single transfer split at one eighth. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V} {v : ℂ}


theorem circle_packet
    (P : PointParity R) (i : TripleIndex → ι) (Q : NativeE1SourcePacket C i)
    (N : ActualNormalizedChart C 2 Q.dagger) (hv : v ≠ 0) (a : PhysicalCircles C v) :
    OriginalE1ComponentData Z i ∧ Z.fields.stressInputs i ∧
      OriginalD6PointDecay Z i ∧ Z.smallTensor i ∧ Z.transferSplit i (1/8) := by
  obtain ⟨cap⟩ := B.has_cap
  have comp := nativeE3E1ComponentData C i B R.current cap N.real hv Q a
  obtain ⟨hr,hl⟩ := measured_odd_decay R.current N hv a
  have small := nativeE4OddToDirectPoint C i Q hr hl
  exact ⟨comp, originalE2StressInputs Q N P, small, nativeE3SmallTensor_direct Z i small,
    nativeE3CommonSplit Z i comp⟩

theorem circle_packet_threshold
    (P : PointParity R) (i : TripleIndex → ι) (Q : NativeE1SourcePacket C i)
    (N : ActualNormalizedChart C 2 Q.dagger) (hv : v ≠ 0) (a : PhysicalCircles C v) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  obtain ⟨cap⟩ := B.has_cap
  obtain ⟨hr,hl⟩ := measured_odd_decay R.current N hv a
  obtain ⟨e,he,hp,hrange,hm⟩ := nativeE4NormalizedTerminalFromOdd C i P Q N cap hv a hr hl
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hrange,?_⟩
  · intro x
    rw [J.cut_kernel he.le x (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.NativeSchwartz.circle_packet
#print axioms XuGap.NativeSchwartz.circle_packet_threshold
end XuGap.NativeSchwartz
