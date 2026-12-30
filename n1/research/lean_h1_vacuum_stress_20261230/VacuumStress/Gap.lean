import VacuumStress.Readout

/-! Conditional gap from sampled label coverage and the density of failed one-bit vacuum tests. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000


open NativeSchwartz VacuumTests
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem gap_from_crossings {κ t : ℝ} {r : ℕ → ℝ}
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (labels : sampledLabels C)
    (hk : κ ≠ 0) (e : Test B₀ ↪ ℕ)
    (ht : 0 ≤ t) (hr : ∀ n, 0 ≤ r n) (hr' : Tendsto r atTop (𝓝 0))
    (charge : sparse {n | r n < slot C κ (TopologicalSpace.denseSeq Momentum) t e n})
    (T₀ : SeparatedTests P P₀ A₀)
    (L : ExteriorTurns R B₀ P₀ A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R P₀ A₀ T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  have cover := (sampled_labels_iff C).mp labels
  have normed := (crossings P cover (TopologicalSpace.denseRange_denseSeq Momentum)
    κ ht e hr hr').mp charge
  exact gap_from_continuum_currents D a k cover hk normed T₀ L spaces full cov X err surface

#print axioms XuGap.VacuumStress.gap_from_crossings

end XuGap.VacuumStress
