import D4Bridge.RawOddShell

/-! Both shell hypotheses of the original terminal come from the same pair of circles, without a uniform starting index over the windows. -/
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


theorem circle_raw_shells (A : C.axialCovariance B) (N : ActualNormalizedChart C κ M)
    (hv : v ≠ 0) (a : PhysicalCircles C v) :
    (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.rightHook.currentCurl z)) ∧
      (∀ z : WeylPair, OriginalE4OddShellBound851 C (F.leftHook.currentCurl z)) := by
  obtain ⟨r,l⟩ := measured_odd_decay A N hv a
  exact ⟨fun z => odd_shell_of_decay (F.right_odd z) (r z),
    fun z => odd_shell_of_decay (F.left_odd z) (l z)⟩

theorem native_packet_from_circles (P : PointParity R)
    (i : TripleIndex → ι) (Q : NativeE4SourcePacket C i)
    (N : ActualNormalizedChart C 2 Q.E1.dagger) (hv : v ≠ 0) (a : PhysicalCircles C v) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  obtain ⟨cap⟩ := B.has_cap
  obtain ⟨r,l⟩ := circle_raw_shells R.current N hv a
  obtain ⟨e,he,hp,hrange,hm⟩ := NativeE4SourcePacket.terminal C i P Q N cap hv a r l
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hrange,?_⟩
  · intro x
    rw [J.cut_kernel he.le x (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.NativeSchwartz.circle_raw_shells
#print axioms XuGap.NativeSchwartz.native_packet_from_circles
end XuGap.NativeSchwartz
