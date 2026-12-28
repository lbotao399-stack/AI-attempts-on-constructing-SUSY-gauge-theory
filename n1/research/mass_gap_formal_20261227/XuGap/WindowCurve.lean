import XuGap.WickField
import XuGap.SpinCircle
import XuGap.SpinTransport

/-!
# A common curve for space-time, point fields and input components

Its real restriction uses a spatial rotation and an ordinary plane
rotation in an adapted frame.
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
variable {u : WeylPair} {m : ℕ}

def TensorWindow.curve (A : TensorWindow B₀ m) (R : PointLorentz C B)
    (r : RestAxes B u) (a : Λ) (h : ∀ v, Z.action.onMomenta a v 0 = v 0) :
    TensorCurve V m where
  rot t := (Z.action.axesOfTime a h).trans (r.turn t)
  xyz := r.after a
  spin := r.fieldTurn R B₀ a
  slots z := A.compress (r.fieldTurn R B₀ a z)
  realTurn := r.after_real a h
  position := r.after_entire a
  output := r.field_entire R B₀ a
  input x i := r.field_entire R B₀ a (A.restore x) (B₀.basis.coord (A.labels i))

structure SpinFactors (B : SpinKinematics Z.action) (g : Λ) where
  u : WeylPair
  frame : RestAxes B u
  rapidity : ℝ
  fixed : Λ
  time : ∀ v, Z.action.onMomenta fixed v 0 = v 0
  eqn : g = frame.returnBoost rapidity * fixed

def SpinKinematics.factors (B : SpinKinematics Z.action) (g : Λ) : SpinFactors B g :=
  Classical.choice (by
    obtain ⟨u,r,t,a,h,e⟩ := B.factor_boost g
    exact ⟨⟨u,r,t,a,h,e⟩⟩)

variable (A : TensorWindow B₀ m) (D : TensorLaw P B₀) {g : Λ} (l : SpinFactors B g)

theorem SpinFactors.position :
    l.frame.after l.fixed (l.rapidity * Complex.I) = Z.action.positionEntry g :=
  (l.frame.after_boost _ _).trans (congrArg _ l.eqn.symm)

include D in
theorem SpinFactors.action :
    l.frame.fieldTurn R B₀ l.fixed (l.rapidity * Complex.I) = R.act g :=
  (D.field_end _ _ _).trans (congrArg _ l.eqn.symm)

#print axioms XuGap.SpinFactors.position
#print axioms XuGap.SpinFactors.action

end XuGap
