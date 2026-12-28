import XuGap.WindowCurve

/-!
# Real covariance and the point Ward identity

Use the same table at the same radius, on the actual finite list of
complete tensors. Only the real rotation laws of the truncated sum enter.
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}

variable {m d : ℕ} (A : TensorWindow B₀ m) (D : TensorLaw P B₀)
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite

def TensorWard (F : PointMultiplet Z.fields.susy V τ) (B₀ : TensorBasis V) : Prop :=
  ∀ y, F.rightHook.q (spinUnit 1) y = 0 →
    ∃ x, F.rightHook.q (spinUnit 1) x = B₀.axis diagonalRate y

def TensorWard.rotation (a : TensorWard F B₀) : PointRotation (F.rightHook.q (spinUnit 1)) :=
  ⟨B₀.axis diagonalRate,a⟩

variable (a : TensorWard F B₀)

def TensorWindow.transport (A : TensorWindow B₀ m) (D : TensorLaw P B₀)
    (a : TensorWard F B₀) : SpinTransport (A.action D (W := a.rotation) rfl) where
  path g := A.curve R (B.factors g).frame (B.factors g).fixed (B.factors g).time
  endpoint g := (B.factors g).rapidity * Complex.I
  position g := (B.factors g).position
  slots g := congrArg A.compress ((B.factors g).action D)
  spin g := (B.factors g).action D
  circle := A.circle

structure EuclideanRows (P : PointParity R) (A : TensorWindow B₀ m)
    (T : PolynomialRows V d m) : Prop where
  parity : T.respects (LinearIsometryEquiv.refl ℝ Momentum) P.sign (A.compress P.sign)
  plane : ∀ {u} (r : RestAxes B u) (g : Λ) (h : ∀ v, Z.action.onMomenta g v 0 = v 0)
    (t : ℝ), T.respects ((Z.action.axesOfTime g h).trans (r.turn t))
      (r.fieldTurn R B₀ g t) (A.compress (r.fieldTurn R B₀ g t))
  circle : ∀ t : ℝ, T.respects (leftPlaneTurn t) (B₀.angle B₀.leftLevel t)
    (A.compress (B₀.angle B₀.leftLevel t))

variable {A} {T : PolynomialRows V d m}

theorem EuclideanRows.real (c : EuclideanRows P A T) : RealCovariance (A.transport D a) T where
  grade := c.parity
  paths g := c.plane _ _ (B.factors g).time
  circle := c.circle

#print axioms XuGap.EuclideanRows.real

end XuGap
