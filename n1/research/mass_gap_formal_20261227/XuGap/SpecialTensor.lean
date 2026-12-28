import XuGap.PhysicalRotation

/-!
# The spin-two field with the prescribed reference value

Its Lorentz type and anchor are specified once. The curl relation
in every physical orientation follows from the reference multiplet.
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
variable {R : PointLorentz C B}

structure SpecialTensor (R : PointLorentz C B) where
  table : SpinSlots 1 (4+1) →ₗ[ℂ] V
  anchor : table (dottedMonomial 4 (spinUnit 0)) = F.Bstar
  even : ∀ v, C.HasParity false (table v)
  rotate : ∀ g d, R.act g (table (dottedMonomial 4 d)) =
    table (dottedMonomial 4 (dottedMap (B.matrix g) d))

variable (A : SpecialTensor R)

def SpecialTensor.site (u : WeylPair) : V := A.table (dottedMonomial 4 (conj u))

theorem SpecialTensor.tensor : DottedTensor C B false A.table := by
  refine ⟨A.even,fun g d => ?_⟩
  rw [← A.rotate]
  exact R.field g _

theorem SpecialTensor.spin (h : B.alignedRays) (u : WeylPair) :
    A.site u ∈ C.evenTypes 2 := A.tensor.exceptional h _

theorem SpecialTensor.curl (h : spinRay u 0 = 1) :
    F.Special (conj u) (oppositeColumn u) (A.site u) := by
  obtain ⟨g,hg⟩ := B.frame_rotation h
  have a := R.special h hg
  rw [← A.anchor,A.rotate,(SpinKinematics.referenceColumns hg).1] at a
  exact a

theorem SpecialTensor.moving {E : ℝ} (h : boostFactor E (1/2) • B.matrix g u = v) :
    A.site v = boostFactor E 2 • R.act g (A.site u) := by
  rw [SpecialTensor.site,SpecialTensor.site,dottedPower_scaled 4 h,map_smul,A.rotate,
    show ((↑(4:ℕ):ℝ)/2) = 2 by norm_num]

#print axioms XuGap.SpecialTensor.tensor
#print axioms XuGap.SpecialTensor.spin
#print axioms XuGap.SpecialTensor.curl
#print axioms XuGap.SpecialTensor.moving

end XuGap
