import PhysicalSector.Measurements
import XuGap.ContinuumGap

/-! Common physical inputs downstream of the construction of the circles.
The final spectral step is the existing theorem on measured circles. -/
noncomputable section
open MeasureTheory Filter Topology Set XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace PhysicalSector

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace Λ]
    {U : SpinStress V} {κ : ℝ} {s : V}

structure CanonicalData (C : MultipletChart Z F) (U : SpinStress V) (κ : ℝ) (s : V) : Prop where
  spin : ∃ (B : SpinKinematics Z.action) (R : PointLorentz C B) (P : PointParity R)
    (B₀ : TensorBasis V), TensorLaw P B₀ ∧ TensorWard F B₀
  real : C.realTests
  labels : C.exhausts
  dagger : ∃ M : V →ₛₗ[starRingEnd ℂ] V, FieldDagger F M ∧ ∀ x y, M (U x y) = U x.swap y.swap
  coefficient : κ ≠ 0
  identity : F.rightHook.StressIdentity U (Complex.I * κ)
  norm : StressNormalization C U
  nonzero : C.mean s ≠ 0
  circles : PhysicalCircles C (C.mean s)

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

set_option maxHeartbeats 700000 in
theorem CanonicalData.measure (h : CanonicalData C U κ s) :
    Measurements Z (C.hookNames U κ Complex.I) := by
  obtain ⟨B, R, P, _⟩ := h.spin
  obtain ⟨M, adj, ht⟩ := h.dagger
  obtain ⟨cap⟩ := B.has_cap
  let i := C.hookNames U κ Complex.I
  have test := C.names_hook U h.norm.even κ Complex.I
  exact measurements C B R.current h.nonzero cap h.real h.circles
    (adj.both ht h.coefficient h.identity) i test
    (cartesian_real_read h.real adj ht (.inl rfl) test)
    h.labels.ward (h.norm.realize P i test (.inl rfl))

set_option maxHeartbeats 700000 in
theorem CanonicalData.spectrum (h : CanonicalData C U κ s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨B, R, P, _⟩ := h.spin
  obtain ⟨M, adj, ht⟩ := h.dagger
  obtain ⟨cap⟩ := B.has_cap
  let i := C.hookNames U κ Complex.I
  have test := C.names_hook U h.norm.even κ Complex.I
  obtain ⟨e, he, hp, hr, hm⟩ := gap_of_measured_circles C B R.current h.nonzero cap
    h.real h.circles adj ht h.coefficient h.identity (.inl rfl) i test h.labels.ward
    (h.norm.realize P i test (.inl rfl))
  refine ⟨e, he, Z.ground_energy, Z.vacuum_susy, hp, ?_, hr, ?_⟩
  · intro v
    rw [J.cut_kernel he.le v (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h), m⟩

#print axioms PhysicalSector.CanonicalData
#print axioms PhysicalSector.CanonicalData.measure
#print axioms PhysicalSector.CanonicalData.spectrum
end PhysicalSector
