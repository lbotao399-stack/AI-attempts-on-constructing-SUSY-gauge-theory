import XuGap.WeightedPair
import XuGap.TensorWeight

/-!
# One-point input for the two-sided radial estimate

All four laws are at the origin. There is no transformation assumption
on the product or either one of its variations.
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


variable {C} {s a d b : V} {u v : WeylPair}

structure LineFrame (C : MultipletChart Z F) (x : Spatial) (u : WeylPair)
    (s a d b : V) where
  v : WeylPair
  frame : SpinFrame Z u v
  y : Spatial
  positions : frame.separation x y
  f : V
  A : V
  D : V
  B : V
  lab : LowLine C s a d b
  axes : LowLine C f A D B
  scalar : frame.component C 0 s f
  current : frame.component C (3/2) a A
  velocity : frame.component C (1/2) d D
  primitive : frame.component C 2 b B

variable (L : LineFrame C x u s a d b)

theorem LineFrame.radial_weight (hx : x ≠ 0) :
    L.frame.weight 2 (C.scaledM x s a d b) (C.scaledM L.y L.f L.A L.D L.B) := by
  rw [C.scaledM_parts,C.scaledM_parts]
  have h₁ := L.primitive.pair L.scalar L.positions hx
    L.lab.primitive.parity.1 L.lab.scalar.parity.1
    L.axes.primitive.parity.1 L.axes.scalar.parity.1 5
  have h₂ := L.scalar.pair L.primitive L.positions hx
    L.lab.scalar.parity.1 L.lab.primitive.parity.1
    L.axes.scalar.parity.1 L.axes.primitive.parity.1 5
  have h₃ := L.velocity.pair L.current L.positions hx
    L.lab.velocity.parity.1 L.lab.current.parity.1
    L.axes.velocity.parity.1 L.axes.current.parity.1 5
  have h₄ := L.current.pair L.velocity L.positions hx
    L.lab.current.parity.1 L.lab.velocity.parity.1
    L.axes.current.parity.1 L.axes.velocity.parity.1 5
  norm_num at h₁ h₂ h₃ h₄
  exact (h₁.sub h₂).add (h₃.add h₄)

include L in
theorem LineFrame.even (hx : x ≠ 0) : EvenWeight Z 2 u (C.scaledM x s a d b) :=
  L.frame.even (L.lab.inner hx L.frame.lab)
    (L.axes.inner (L.positions.nonzero hx) L.frame.axes) (L.radial_weight hx)

#print axioms XuGap.LineFrame.radial_weight
#print axioms XuGap.LineFrame.even

end XuGap
