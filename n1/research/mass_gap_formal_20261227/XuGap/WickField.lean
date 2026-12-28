import XuGap.WickProduct
import XuGap.SpinExponential
import XuGap.TensorCurve

/-!
# The compact time-space turn on the physical field labels

The sign in the exponent gives the inverse longitudinal action at
the same imaginary angle as the Cartesian position matrix.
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
variable {u : WeylPair} (r : RestAxes B u) (a : Λ)
    (h : ∀ v, Z.action.onMomenta a v 0 = v 0)
    {m : ℕ} (A : TensorWindow B₀ m)

def TensorBasis.planeLevel (B₀ : TensorBasis V) (i : B₀.L.indices) : ℂ := -pairWeight i.2

variable (D : TensorLaw P B₀)

include D in
theorem TensorLaw.plane_end (t : ℝ) :
    B₀.angle B₀.planeLevel (t*Complex.I) = R.pull t := by
  apply B₀.basis.ext
  intro i
  rw [B₀.angle_basis,PointLorentz.pull,D.basis_weight t _ (B.forward_symbol t),
    Complex.ofReal_exp,Complex.ofReal_mul]
  have k : Complex.I * (t * Complex.I) * B₀.planeLevel i = t * (pairWeight i.2:ℂ) := by
    unfold TensorBasis.planeLevel
    rw [← mul_assoc,mul_right_comm Complex.I (t:ℂ) Complex.I,Complex.I_mul_I]
    ring
  rw [k]

variable (B₀ R) in
def RestAxes.fieldTurn (z : ℂ) : Module.End ℂ V :=
  (R.act r.rot⁻¹).comp ((B₀.angle B₀.planeLevel z).comp (R.act (r.rot * a)))

variable (B₀ R) in
theorem RestAxes.field_entire (v : V) (f : V →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun z => f (r.fieldTurn R B₀ a z v)) :=
  B₀.angle_entire B₀.planeLevel (R.act (r.rot * a) v) (f.comp (R.act r.rot⁻¹))

include D in
theorem TensorLaw.field_end (t : ℝ) :
    r.fieldTurn R B₀ a (t*Complex.I) = R.act (r.returnBoost t * a) := by
  rw [RestAxes.fieldTurn,D.plane_end,RestAxes.returnBoost,PointLorentz.pull]
  apply LinearMap.ext
  intro v
  simp only [map_mul,Module.End.mul_apply,LinearMap.comp_apply]

#print axioms XuGap.TensorLaw.plane_end
#print axioms XuGap.RestAxes.field_entire
#print axioms XuGap.TensorLaw.field_end

end XuGap
