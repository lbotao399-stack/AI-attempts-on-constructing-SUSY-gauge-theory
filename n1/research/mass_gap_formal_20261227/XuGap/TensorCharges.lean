import XuGap.TensorSlope

/-!
# Dotted variations preserve the left spin decomposition

Take the left derivative of the real covariance law on every field.
The variation of the dotted spinor contributes only to the other derivative.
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
theorem TensorLaw.commutes {L : SpinPath} (A : TensorRate L) (d : WeylPair) (v : V) :
    B₀.axis A (F.rightHook.q d v) = F.rightHook.q d (B₀.axis A v) := by
  apply output_ext
  intro f
  have e := D.rate A (F.rightHook.q d v) f
  have step (i : Fin 2) := (L.dotted_rate d i).mul (D.rate A v (f.comp (F.rightHook.bar i)))
  have h := (step 0).add (step 1)
  simp only [L.dotted_zero,zero_mul,zero_add,LinearMap.comp_apply] at h
  simp only [R.right,B.track_read] at e
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,smul_eq_mul] at e ⊢
  exact e.unique h

include D in
theorem TensorLaw.left_dotted (d : WeylPair) (v : V) :
    F.rightHook.q d (B₀.leftSquare v) = B₀.leftSquare (F.rightHook.q d v) := by
  rw [B₀.square_formula]
  simp only [angularSquare,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,map_add,map_smul,D.commutes]

include D in
theorem TensorLaw.scalar (v : V) (h : ∀ g, R.act g v = v) : B₀.leftSquare v = 0 := by
  rw [B₀.square_formula]
  simp only [angularSquare,LinearMap.add_apply,LinearMap.smul_apply,
    Module.End.mul_apply,D.invariant _ h,map_zero,add_zero,smul_zero]

#print axioms XuGap.TensorLaw.commutes
#print axioms XuGap.TensorLaw.left_dotted
#print axioms XuGap.TensorLaw.scalar

end XuGap
