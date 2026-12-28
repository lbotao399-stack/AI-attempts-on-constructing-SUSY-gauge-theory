import XuGap.EuclideanSite

/-!
# Transfer to the full family of oriented segments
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

def EuclideanInputs (X : ChiralProduct P W s l Φ L) (h : R.Weights)
    (Δ : AngularExpansion UnitSphere₃ E₁ E₂) : Prop :=
  ∀ ω : UnitSphere₃, ω.val 0 = 0 →
    ∃ G : GradientOPE C s (halfSite ω) P₀ E₂, ∀ u, ∀ hu : spinRay u 0 = 1,
      ⟪ω.val,spinRay u⟫_ℝ = 0 → Nonempty (AngularRay X h Δ ω G (B.rest hu))

variable {X h Y}

include A T a₁ in
theorem EuclideanInputs.oriented (d₀ : RadialInputs Y s) (b₀ : EuclideanInputs X h Δ) :
    OrientedSegments C B s := by
  intro w hw ht
  let ω : UnitSphere₃ := ⟨w,hw⟩
  have h₀ : ω.val 0 = 0 := ht
  obtain ⟨G,k⟩ := b₀ ω h₀
  refine ⟨halfSite ω,halfSite_ne h₀,halfSite_image h₀,G.gradient h A X Δ ω,?_⟩
  intro u hu hw₀
  obtain ⟨b⟩ := k u hu hw₀
  have hx := halfSite_normal h₀ hw₀
  exact ⟨⟨Y.oriented T X.src P.axial (B.rest hu) hx⟩,
    b.matched A T a₁ d₀ (halfSite_norm h₀) hx⟩

#print axioms XuGap.EuclideanInputs.oriented

end XuGap
