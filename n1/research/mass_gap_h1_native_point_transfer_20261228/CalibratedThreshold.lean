import D4Bridge.GramGap

/-! A common cutoff from the normalized chart and the two physical circles. The point-decay argument uses the compact Ward span supplied by chart exhaustion. -/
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

theorem measured_threshold (P : PointParity R) (N : ActualNormalizedChart C κ M)
    (hv : v ≠ 0) (a : PhysicalCircles C v) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by

  obtain ⟨cap⟩ := B.has_cap
  have par := labels_parity N.labelParity
  have ordinary := weak_ordinary C par κ ((current_limit_iff P κ).mp N.norm.charge)
  obtain ⟨e,he,hp,hr,hm⟩ := gap_of_current_circles C B R.current hv cap N.real a
    N.nonzero N.names.ward (physicalStress C par κ ordinary)
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro x
    rw [J.cut_kernel he.le x (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.NativeSchwartz.measured_threshold
end XuGap.NativeSchwartz
