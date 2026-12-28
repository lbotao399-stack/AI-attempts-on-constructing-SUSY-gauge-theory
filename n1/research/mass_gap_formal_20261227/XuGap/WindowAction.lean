import XuGap.TensorWindow
import XuGap.TensorContent
import XuGap.TensorReadout

/-!
# Parity, spin and Ward rotations on a list of tensor components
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
variable {m : ℕ} (A : TensorWindow B₀ m)

theorem TensorBasis.central_axis (B₀ : TensorBasis V) (a : B₀.L.copy → ℂ) {L : SpinPath}
    (G : TensorRate L) (v : V) :
    B₀.central a (B₀.axis G v) = B₀.axis G (B₀.central a v) := by
  suffices (B₀.central a).comp (B₀.axis G) = (B₀.axis G).comp (B₀.central a)
    from LinearMap.congr_fun this v
  apply B₀.ext
  intro k x
  simp only [LinearMap.comp_apply,B₀.axis_read,B₀.central_read,map_smul]

def TensorWindow.compress (f : Module.End ℂ V) : Module.End ℂ (SlotSpace m) :=
  A.read.comp (f.comp A.restore)

theorem TensorWindow.descend (f : Module.End ℂ V)
    (h : ∀ v, B₀.central A.mask (f v) = f (B₀.central A.mask v)) (v : V) :
    A.read (f v) = A.compress f (A.read v) := by
  rw [compress,LinearMap.comp_apply,LinearMap.comp_apply,A.restore_read,← h,
    ← A.restore_read,A.read_restore]

def TensorWindow.action (D : TensorLaw P B₀) {W : PointRotation (F.rightHook.q (spinUnit 1))}
    (a : W.act = B₀.axis diagonalRate) : TensorReadout P W m where
  read := A.read
  sign := A.compress P.sign
  rep g := A.compress (R.act g)
  left := A.compress (B₀.axis diagonalRate)
  parity := A.descend _ fun v => (D.central_parity _ v).symm
  group g := A.descend _ (D.central_turn _ g)
  cartan v := by rw [a]; exact A.descend _ (B₀.central_axis _ _) v

#print axioms XuGap.TensorBasis.central_axis
#print axioms XuGap.TensorWindow.descend

end XuGap
