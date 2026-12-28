import XuGap.TensorCartan
import XuGap.TensorWeights

/-!
# The rotation shell uses the original supersymmetry action

Identify the shell Ward generator with the Cartan derivative on tensor
labels. The primitive on point fields is obtained by shrinking the shell.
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
variable (D : TensorLaw P B₀)

variable {T U I : Type} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U] {a : RotationTests T}
    {φ : T →ₗ[ℂ] V →ₗ[ℂ] U} (S : RotationShell F.fields a φ I)

omit [MeasurableSpace Λ] in
theorem PointMultiplet.reference_charge (F : PointMultiplet Z.fields.susy V τ) :
    F.rightHook.q (spinUnit 1) = F.fields.q := spinColumn_unit F.bar 1

def RotationShell.reference (S : RotationShell F.fields a φ I) :
    PointRotation (F.rightHook.q (spinUnit 1)) where
  act := S.rotation
  ward := by rw [F.reference_charge]; exact S.point_rotation

variable (a₀ : S.rotation = B₀.axis diagonalRate)

include D a₀ in
theorem RotationShell.current_weight : LeftCurrent S.reference :=
  D.current (W := S.reference) a₀

def RotationShell.angular (S : RotationShell F.fields a φ I) (D : TensorLaw P B₀)
    (a₀ : S.rotation = B₀.axis diagonalRate) : LeftCasimir P S.reference :=
  D.left (W := S.reference) a₀

#print axioms XuGap.PointMultiplet.reference_charge
#print axioms XuGap.RotationShell.current_weight

end XuGap
