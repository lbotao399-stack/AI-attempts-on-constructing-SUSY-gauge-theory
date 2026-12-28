import XuGap.SpinRaySlope
import XuGap.TensorCharges
import XuGap.LeftCasimir

/-!
# Cartan weights from real Lorentz covariance of the physical multiplet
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

include D in
theorem TensorLaw.first_weight : B₀.axis diagonalRate (F.J 0 0) = (1/2:ℂ) • F.J 0 0 := by
  apply output_ext
  intro f
  have e := D.rate diagonalRate (F.J 0 0) f
  have h := rayFactor_slope.mul (LeftSlope.const (f (F.J 0 0)))
  simp only [mul_zero,add_zero] at h
  simp only [R.track_current,map_smul,smul_eq_mul] at e ⊢
  exact e.unique h

include D in
theorem TensorLaw.null_weight (v : V) :
    B₀.axis diagonalRate (F.nullD (spinUnit 0) v) =
      (1/2:ℂ) • F.nullD (spinUnit 0) v + F.nullD (spinUnit 0) (B₀.axis diagonalRate v) := by
  apply output_ext
  intro f
  have e := D.rate diagonalRate (F.nullD (spinUnit 0) v) f
  have h := rayFactor_slope.mul (D.rate diagonalRate v (f.comp (F.nullD (spinUnit 0))))
  simp only [rayFactor_zero,one_mul,LinearMap.comp_apply,D.track_start] at h
  simp only [R.track_derivative,map_add,map_smul,smul_eq_mul] at e ⊢
  exact e.unique h

variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    (a : W.act = B₀.axis diagonalRate)

include D a in
theorem TensorLaw.current : LeftCurrent W := by
  constructor
  · rw [a,D.first_weight]
  · intro d v
    rw [a,D.commutes]

include D a in
theorem TensorLaw.cartan : ReferenceCartan W := by
  intro v
  rw [a,D.null_weight]

def TensorLaw.left (D : TensorLaw P B₀) {W : PointRotation (F.rightHook.q (spinUnit 1))}
    (a : W.act = B₀.axis diagonalRate) : LeftCasimir P W where
  op := B₀.leftSquare
  spectrum := B₀.central_spectrum _
  rotate := D.central_turn _
  grade := D.central_parity _
  dotted := D.left_dotted
  scalar := D.scalar
  trivial := fun _ h => by rw [a]; exact B₀.trivial_left h
  cartan := D.cartan a

#print axioms XuGap.TensorLaw.first_weight
#print axioms XuGap.TensorLaw.null_weight
#print axioms XuGap.TensorLaw.current
#print axioms XuGap.TensorLaw.cartan

end XuGap
