import XuGap.ComponentWeights

/-!
# A derived line frame for both positions of the physical product
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u v : WeylPair} {s one : V} {x y : Spatial} {T : SpinFrame Z u v}
    {z : ℂ} (d : B.frames) (P : CapLift Z.action)
    (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = z)
    (a : ∀ g, A.act g s = s) (b : T.aligned B) (p : T.separation x y)

def SpinMultiplet.line (A : SpinMultiplet C B R) (d : B.frames) (P : CapLift Z.action)
    (h : PointScalar F s) (k : ScalarIdentity F one)
    (hn : C.normalizedUnit one) (hs : C.HasParity false s)
    (hz : C.point s Z.fields.vacuum Z.fields.vacuum = z)
    (a : ∀ g, A.act g s = s) (b : T.aligned B) (p : T.separation x y) :
    LineFrame C x u (s-z • one) (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))) where
  v := v
  frame := T
  y := y
  positions := p
  f := s-z • one
  A := F.rayCurrent v
  D := F.oneForm (spaceVector y) (conj v)
  B := F.movingPrimitive (spaceVector y) v (spinPartner (conj v)) (R (dottedQuartic v))
  lab := A.low_line d P h k hn hs hz _ _
  axes := A.low_line d P h k hn hs hz _ _
  scalar := A.scalar_weight k hn a z
  current := A.current_weight b
  velocity := A.velocity_weight b p
  primitive := A.primitive_weight b p

include A d P h k hn hs hz a b p in
theorem SpinMultiplet.radial (hx : x ≠ 0) :
    let primitive := F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (R (dottedQuartic u))
    MovingSite F x u (spinPartner (conj u)) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) primitive ∧
    EvenWeight Z 2 u (C.scaledM x (s-z • one) (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) primitive) :=
  ⟨(h.paired x T.lab (A.curl T.lab)).2,(A.line d P h k hn hs hz a b p).even hx⟩

#print axioms XuGap.SpinMultiplet.radial

end XuGap
