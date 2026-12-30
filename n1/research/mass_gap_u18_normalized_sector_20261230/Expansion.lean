import PhysicalSector.Canonical
import WardLib.Glue

/-! Common H1 hypotheses immediately after taking the short-distance
limits. A single frame, a single chiral collision, and one angular
column at all spatial directions. No circle or spectral gap is input. -/
noncomputable section
open MeasureTheory Set XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate
namespace PhysicalSector

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace Λ]
    {U : SpinStress V} {κ : ℝ} {s l : V}

inductive Expansion (C : MultipletChart Z F) (U : SpinStress V) (κ : ℝ) (s l : V) : Prop where
  | mk {B : SpinKinematics Z.action} {R : PointLorentz C B} {P : PointParity R}
      {B₀ : TensorBasis V} {W : PointRotation (F.rightHook.q (spinUnit 1))}
      {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
      {E₁ E₂ : Type}
      [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
      [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
      {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {K : AngularColumn P₀ E₂}
      {Y : SpecialTensor R} {M : V →ₛₗ[starRingEnd ℂ] V}
      (D : TensorLaw P B₀) (act : W.act = B₀.axis diagonalRate)
      (real : C.realTests) (test : C.allTests) (names : C.exhausts)
      (adj : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
      (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
      (norm : StressNormalization C U)
      (X : ChiralProduct P W s l Φ L) (rad : ShortRadial Y s)
      (sp : SpacelikeInputs X D.weights Δ K)

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

set_option maxHeartbeats 900000 in
theorem Expansion.canonical (h : Expansion C U κ s l) :
    C.allTests ∧ ScalarSource C s l ∧ CanonicalData C U κ s := by
  cases h with
  | @mk B R P B₀ W I P₀ Φ L E₁ E₂ _ _ _ _ _ _ Δ K Y M D act real test names adj ht hk ha norm X rad sp =>
    have ward : TensorWard F B₀ := by
      intro y hy
      rw [← act]
      exact W.ward y hy
    have circ := GlueLemma.circles_of_spacelike (D.content act) (D.current act) D.weights X rad sp
    exact ⟨test, X.src, ⟨B, R, P, B₀, D, ward⟩, real, names, ⟨M, adj, ht⟩, hk, ha, norm,
      fun e => X.nonzero (by simp [e]), circ⟩

theorem Expansion.spectrum (h : Expansion C U κ s l) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) :=
  h.canonical.2.2.spectrum

#print axioms PhysicalSector.Expansion
#print axioms PhysicalSector.Expansion.canonical
#print axioms PhysicalSector.Expansion.spectrum
end PhysicalSector
