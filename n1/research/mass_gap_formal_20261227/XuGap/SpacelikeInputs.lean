import XuGap.AngularColumn
import XuGap.ShortRadial

/-!
# Replacing global weighted expansions by short-distance ones

The gradient is supplied at the two basis columns, without the
order, a family linear in spin or finite-separation remainders.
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

def SpacelikeInputs (X : ChiralProduct P W s l Φ L) (h : R.Weights)
    (Δ : AngularExpansion UnitSphere₃ E₁ E₂) (K : AngularColumn P₀ E₂) :=
  ∀ ω : UnitSphere₃, ω.val 0 = 0 → ShortGradient C (halfSite ω) s ∧
    ∀ u, ∀ hu : spinRay u 0 = 1, ⟪ω.val,spinRay u⟫_ℝ = 0 →
      Nonempty (AngularSheet X h Δ ω K (B.rest hu))

variable {X h} {K : AngularColumn P₀ E₂}

omit [FiniteDimensional ℂ E₁] in
theorem SpacelikeInputs.euclidean (j : SpacelikeInputs X h Δ K) : EuclideanInputs X h Δ := by
  intro ω ht
  obtain ⟨f,g⟩ := j ω ht
  obtain ⟨v⟩ := f.realize X.src.scalar.1 (halfSite_ne ht)
  refine ⟨K.pair v (halfSite_ne ht),fun u hu hp => ?_⟩
  obtain ⟨b⟩ := g u hu hp
  exact ⟨b.ray ht v⟩

#print axioms XuGap.SpacelikeInputs.euclidean

end XuGap
