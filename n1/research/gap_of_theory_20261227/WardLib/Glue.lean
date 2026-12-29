import D4Bridge.CurrentCircles
import D4Bridge.PhysicalStress
import D4Bridge.WeakNormalization
import D4Bridge.PointLabels
import D4Bridge.SlotMeasurements
import D4Bridge.ChartWard
import XuGap.SurfaceCircles
import XuGap.TensorContent

/-! Glue: the spacelike two-field chain of XuGap (`ShortRadial`, `SpacelikeInputs`)
joined to `gap_of_current_circles`. Upstream 1959a5d25, Lean 4.19. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace GlueLemma
open XuGap XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace Λ]
    {B : SpinKinematics Z.action} {R : PointLorentz C B} {P : PointParity R}
    {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {s l : V} {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {K : AngularColumn P₀ E₂}
    {Y : SpecialTensor R}

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ]
    [SecondCountableTopology Λ]

/-- The chain alone: spacelike two-field data give the physical circles at `v = C.mean s`. -/
theorem circles_of_spacelike {D : LeftCasimir P W} (A : DottedContent D) (a₁ : LeftCurrent W)
    (h : R.Weights) (X : ChiralProduct P W s l Φ L)
    (rad : ShortRadial Y s) (sp : SpacelikeInputs X h Δ K) :
    PhysicalCircles C (C.mean s) := by
  obtain ⟨T⟩ := B.has_cap
  have seg := sp.euclidean.oriented A T a₁ (rad.inputs T X.src P)
  exact (seg.matches X.src (seg.axial R.current P.axial)).physical X.src T
    (seg.axial R.current P.axial)

/-- Glue lemma. Conclusion of `gap_of_current_circles`, premises of the spacelike chain. -/
theorem gap_of_spacelike {D : LeftCasimir P W} (A : DottedContent D) (a₁ : LeftCurrent W)
    (h : R.Weights) (X : ChiralProduct P W s l Φ L)
    (rad : ShortRadial Y s) (sp : SpacelikeInputs X h Δ K)
    (k : C.realTests) (cover : pointLabels C)
    {κ : ℝ} (hk : κ ≠ 0) (charge : weakNormalization C κ) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  obtain ⟨T⟩ := B.has_cap
  have par := labels_parity P.label
  have hv : C.mean s ≠ 0 := fun e => X.nonzero (by simp [e])
  exact gap_of_current_circles C B R.current hv T k (circles_of_spacelike A a₁ h X rad sp) hk
    (ward_of_tests (tests_of_points cover) par)
    (physicalStress C par κ (weak_ordinary C par κ charge))

/-- The same with the four spin premises taken from one tensor law. -/
theorem gap_of_spacelike_tensors {B₀ : TensorBasis V} (D : TensorLaw P B₀)
    (hW : W.act = B₀.axis diagonalRate) (X : ChiralProduct P W s l Φ L)
    (rad : ShortRadial Y s) (sp : SpacelikeInputs X D.weights Δ K)
    (k : C.realTests) (cover : pointLabels C)
    {κ : ℝ} (hk : κ ≠ 0) (charge : weakNormalization C κ) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 :=
  gap_of_spacelike (D.content hW) (D.current hW) D.weights X rad sp k cover hk charge

end GlueLemma
#print axioms GlueLemma.circles_of_spacelike
#print axioms GlueLemma.gap_of_spacelike
#print axioms GlueLemma.gap_of_spacelike_tensors
