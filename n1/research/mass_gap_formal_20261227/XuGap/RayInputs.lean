import XuGap.MatchedRay

/-!
# Rotation, angular and radial hypotheses for a single ray

Only the Euclidean spectators, rotation tests and finite tensor
spaces are auxiliary. Every physical readout is in the given chart.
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}
variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}

structure RayInputs (C : MultipletChart Z F) (x : Spatial) (s b : V)
    (u z : WeylPair) (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart)
    (E W I' : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W] where
  R : RotationFields V
  slot : RotationSlot F R u z
  tests : RotationTests E
  coupling : E →ₗ[ℂ] V →ₗ[ℂ] W
  shell : RotationShell R tests coupling I'
  g : DottedFrame S (conj u) R.q
  β : PointBoost R.q
  mean : CollisionDescent K L g u β shell
  angular : AngularMotion D K.N (conj u) (R.along u) R.q
  stabilizer : AngularStabilizer angular β K.w
  shared : C.sharedRay mean.U angular.U (D.ev K.w) x s u
  segment : SegmentTurn C x u s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b
  axes : PointAxes C segment.frame β
  M : WilsonWord (H →L[ℂ] H)
  N : WilsonWord (H →L[ℂ] H)
  m : ℕ
  i : ℕ
  expansion : WilsonAlong J m M
    (C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
  reference : WilsonAlong J i N
    (C.logM segment.y segment.f segment.A segment.D segment.B)
  dotted : ∀ j, C.dottedTerm j (g.act (S.component j K.v))

def RayInputsAvailable (C : MultipletChart Z F) (x : Spatial) (s b : V)
    (u z : WeylPair) (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart) :=
  ∃ (E W I' : Type) (_ : AddCommGroup E) (_ : Module ℂ E) (_ : AddCommGroup W)
    (_ : Module ℂ W), Nonempty (RayInputs C x s b u z K L E W I')

theorem RayInputsAvailable.realize (h : RayInputsAvailable C x s b u z K L)
    (hx : x ≠ 0) (r : MovingSite F x u z s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u)) b)
    (a : WilsonAlong J n (K.ray (conj u)) (C.logN x s (F.oneForm (spaceVector x) (conj u)))) :
    Nonempty (PhysicalMatch C x s u z (K.physical C L n)) := by
  obtain ⟨E,W,I',aE,mE,aW,mW,⟨d⟩⟩ := h
  exact d.mean.matched d.angular hx d.slot r d.stabilizer d.shared a d.segment d.axes
    d.expansion d.reference d.dotted

#print axioms XuGap.RayInputsAvailable.realize

end XuGap
