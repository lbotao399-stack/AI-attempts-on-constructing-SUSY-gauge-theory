import XuGap.VectorMotion

/-!
# The mixed primitive as a charge and a null derivative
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

def PointMultiplet.mixedReading (F : PointMultiplet Z.fields.susy V τ)
    (x u : WeylPair) : V :=
  (1/2:ℂ) • spinEval x F.Q (F.rayCurrent u) -
    (-1/(2*F.cX)) • F.rightHook.direction (F.axialState (x,conj u)) u (conj u)

theorem PointMultiplet.mixed_read (F : PointMultiplet Z.fields.susy V τ) (x u : WeylPair) :
    spinEval u (fun k => spinEval x (fun i => F.mixedAt (conj u) i k)) =
      F.mixedReading x u := by
  rw [mixedReading,F.ray_read,F.axial_slots_read,HookFrame.direction_read]
  simp only [mixedAt,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

theorem PointMultiplet.mixed_scale (F : PointMultiplet Z.fields.susy V τ)
    (r : ℝ) (x u : WeylPair) :
    F.mixedReading x ((r:ℂ) • u) = (r:ℂ)^3 • F.mixedReading x u := by
  rw [← F.mixed_read,← F.mixed_read,conj_real_smul]
  simp only [mixedAt,polarA,HookFrame.p,HookFrame.j,HookFrame.q,spinEval,Pi.smul_apply,
    smul_eq_mul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)

theorem SpinMultiplet.mixed (g : Λ) (x u : WeylPair) :
    A.act g (F.mixedReading x u) = F.mixedReading (B.matrix g x) (B.matrix g u) := by
  rw [PointMultiplet.mixedReading,PointMultiplet.mixedReading,map_sub,map_smul,A.left,
    A.current,map_smul,A.derivative,A.axial]
  simp only [SpinKinematics.row,dottedMap,LinearMap.coe_mk,AddHom.coe_mk,
    starRingEnd_self_apply]

#print axioms XuGap.PointMultiplet.mixed_read
#print axioms XuGap.PointMultiplet.mixed_scale
#print axioms XuGap.SpinMultiplet.mixed

end XuGap
