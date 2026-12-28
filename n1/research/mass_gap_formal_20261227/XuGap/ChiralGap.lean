import XuGap.EuclideanInputs
import XuGap.OrientedGap

/-!
# Gap from one scalar relation and the angular and radial expansions

The primitive in the local chiral relation is arbitrary. The same
finite part is used to construct the actual gradient on all directions.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}
variable (X : ChiralProduct P W s l Φ L)
variable {E₁ E₂ : Type}
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
  {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {ω : UnitSphere₃}
variable (Y : SpecialTensor R) (T : CapLift Z.action) (a₁ : LeftCurrent W)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (k : C.realTests)
variable {U : SpinStress V} {κ : ℝ} {η₀ : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (hl : η₀ = Complex.I ∨ η₀ = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ η₀) p.1 p.2.1 p.2.2))

include A T a₁ k hM ht hk ha hl matchTest in
theorem MultipletChart.gap_of_chiral_product
    (d₀ : RadialInputs Y s) (b₀ : EuclideanInputs X h Δ)
    (loc : OperatorLocality Z.fields)
    (ward : WardLocality Z.fields) (hi : ∀ p, Z.fields.conjugate (i p) = i p)
    (stress : StressSystem Z.fields i) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have hv : C.mean s ≠ 0 := by
    intro q
    exact X.nonzero (by simp [q])
  exact C.gap_of_oriented B R.current T k X.src hv P.axial hM ht hk ha hl i matchTest
    (b₀.oriented A T a₁ d₀) loc ward hi stress

#print axioms XuGap.MultipletChart.gap_of_chiral_product

end XuGap
