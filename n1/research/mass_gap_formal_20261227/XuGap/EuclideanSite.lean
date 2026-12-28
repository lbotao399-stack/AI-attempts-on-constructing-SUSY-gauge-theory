import XuGap.AngularRay

/-!
# Restriction of the Euclidean sphere to the real spatial slice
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

def halfSite (ω : UnitSphere₃) : Spatial := (1/2:ℝ) • spatialPart ω.val

theorem halfSite_image (ht : ω.val 0 = 0) :
    spaceVector (halfSite ω) = (1/2:ℝ) • ω.val := by
  rw [halfSite,map_smul,spatial_of_zero_time ht]

theorem halfSite_norm (ht : ω.val 0 = 0) : ‖halfSite ω‖ = 1/2 := by
  rw [← spaceVector_norm,halfSite_image ht,norm_smul,ω.property]
  norm_num

theorem halfSite_ne (ht : ω.val 0 = 0) : halfSite ω ≠ 0 := by
  intro h
  have d := halfSite_norm ht
  rw [h,norm_zero] at d
  norm_num at d

theorem halfSite_normal (ht : ω.val 0 = 0) (hw : ⟪ω.val,spinRay u⟫_ℝ = 0) :
    ⟪spaceVector (halfSite ω),spinRay u⟫_ℝ = 0 := by
  rw [halfSite_image ht,real_inner_smul_left,hw,mul_zero]

#print axioms XuGap.halfSite_image
#print axioms XuGap.halfSite_norm
#print axioms XuGap.halfSite_ne
#print axioms XuGap.halfSite_normal

end XuGap
