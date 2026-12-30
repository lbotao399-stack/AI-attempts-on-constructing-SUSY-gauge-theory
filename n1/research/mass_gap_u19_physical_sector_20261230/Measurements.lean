import WardLib.Glue

/-! A common part of the H1 implication with the measured stress labels
kept explicit. Compare D4Bridge.CurrentCircles and D4Bridge.MeasuredCircles. -/
noncomputable section
open MeasureTheory Filter Topology Set XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace PhysicalSector

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {v : ℂ}

structure Measurements (Z : ContinuumSector J Λ ι) (i : TripleIndex → ι) : Prop where
  stress : Nonempty (StressSystem Z.fields i)
  real : ∀ p, realReading Z (i p)
  fifth : Z.smallTensor i
  components : ∀ p, ∃ R : ℝ, 0 ≤ R ∧
    (∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖Z.tensorFamily i p E‖ ≤ R * E^5) ∧
    StrictVacuum (Z.tensorFamily i p) Z.fields.vacuum ∧
    ∀ E, 0 < E → E ≤ 1/8 → ∀ n : ℕ,
      ‖Z.shell.innerCut (Z.tensorFamily i p) E n‖ ≤ R * E^5 * (1/2:ℝ)^(3*n)
  split : Z.transferSplit i (1/8)

theorem measured_gap {i : TripleIndex → ι} (h : Measurements Z i) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ j, Z.fields.susy.Q j Z.fields.vacuum = 0 ∧ Z.fields.susy.bar j Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ y : H, J.cut e y = ⟪(Z.fields.vacuum : H),y⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨W⟩ := h.stress
  obtain ⟨e, he, hp, hr, hm⟩ := gap_of_measured_split i W h.real h.fifth
    (by norm_num : (0 : ℝ) < 1/8) (by norm_num) h.split
  refine ⟨e, he, Z.ground_energy, Z.vacuum_susy, hp, ?_, hr, ?_⟩
  · intro y
    rw [J.cut_kernel he.le y (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h), m⟩

variable [MeasurableSpace Λ] [IsTopologicalGroup Λ] [BorelSpace Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

set_option maxHeartbeats 800000 in
theorem measurements (C : MultipletChart Z F)
    (B : SpinKinematics Z.action) (hb : C.axialCovariance B) (hv : v ≠ 0)
    (A : CapLift Z.action) (k : C.realTests) (c : PhysicalCircles C v)
    {U : SpinStress V} {κ : ℝ} (hp : StressPair F U κ)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ Complex.I) p.1 p.2.1 p.2.2))
    (real : ∀ p, realReading Z (i p)) (w : WardLocality Z.fields)
    (stress : StressSystem Z.fields i) : Measurements Z i := by
  obtain ⟨d, d'⟩ := c.both A k (S := 1)
  obtain ⟨r, r'⟩ := profile_pair A k
    (fun y hy he => refined_profile (fine_of_ward w) (Classical.choice (c y hy he)))
  have q : Z.smallTensor i := small_of_pair C B hb hv d d' hp (.inl rfl) i matchTest w r r'
  obtain ⟨P⟩ := F.small_core U 0
  have hr : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.RootedGradient 1 (C.wordChart P).primary v y := by
    rw [C.word_primary]
    exact d
  have hl : ∀ y : Momentum, ‖y‖ = 1 → y 0 = 0 →
      Z.shell.reflect.RootedGradient 1 (C.wordChart P).secondary (conj v * Complex.I) y := by
    rw [C.word_secondary]
    exact d'
  have comp := component_of_pair (C.wordChart P) hv hr hl
    (restrict_pair P hp) (.inl rfl) B (C.word_covariance P hb) i
    (C.word_test P i matchTest) P.small
  refine ⟨⟨stress⟩, real, q, comp, ?_⟩
  choose R hn _ _ t using comp
  refine Z.split_of_tail i Z.shell_agrees (C := ∑ p, R p) ?_
  intro p E he hu j
  refine (t p E he hu j).trans ?_
  have g : R p ≤ ∑ a, R a :=
    Finset.single_le_sum (f := R) (fun a _ => hn a) (Finset.mem_univ _)
  gcongr

#print axioms PhysicalSector.Measurements
#print axioms PhysicalSector.measured_gap
#print axioms PhysicalSector.measurements
end PhysicalSector
