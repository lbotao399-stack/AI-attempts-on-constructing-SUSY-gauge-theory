import XuGap.ReferenceLine
import XuGap.CircleInputs

/-!
# A single laboratory expansion for the two frames

The reference axes use the same rotation as the fluctuation at large
radius. Thus the finite part, energy exponent and Wilson coefficients
are fixed before conjugating the two-sided weighted remainder.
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
variable {Ω A B I : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
    {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart}
    {x : Spatial} {s one b : V} {u z y : WeylPair} {v : ℂ} {w : Momentum}
    {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]

structure LaboratoryRay (C : MultipletChart Z F) (x : Spatial) (s b : V)
    (u z : WeylPair) (T : SpinFrame Z u y)
    (K : UnitGradient D S P (H →L[ℂ] H)) (L : FinitePart)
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
  axes : PointAxes C T β
  M : WilsonWord (H →L[ℂ] H)
  m : ℕ
  expansion : WilsonAlong J m M
    (C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
  dotted : ∀ j, C.dottedTerm j (g.act (S.component j K.v))

variable (r : LineFrame C x u (s-v • one) (F.rayCurrent u)
    (F.oneForm (spaceVector x) (conj u)) b)
    (k : ScalarIdentity F one) (h : C.normalizedUnit one)
    (a : LaboratoryRay C x s b u z r.frame K L E W I')

omit [FiniteDimensional ℂ A] in
include k h a in
theorem LaboratoryRay.complete (hx : x ≠ 0) :
    RayInputsAvailable C x s b u z K L :=
  ⟨E,W,I',inferInstance,inferInstance,inferInstance,inferInstance,⟨{
    R := a.R
    slot := a.slot
    tests := a.tests
    coupling := a.coupling
    shell := a.shell
    g := a.g
    β := a.β
    mean := a.mean
    angular := a.angular
    stabilizer := a.stabilizer
    shared := a.shared
    segment := r.segment k h
    axes := a.axes
    M := a.M
    N := a.M.rotate r.frame.axesBoost
    m := a.m
    i := a.m
    expansion := a.expansion
    reference := r.reference k h hx a.expansion
    dotted := a.dotted }⟩⟩

#print axioms XuGap.LaboratoryRay.complete

end XuGap
