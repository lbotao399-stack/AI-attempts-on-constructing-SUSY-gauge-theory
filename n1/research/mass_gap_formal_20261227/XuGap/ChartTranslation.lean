import XuGap.RayMotion

/-!
# The right-handed direction in the continuum translation action
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}


variable (C : MultipletChart Z F) {e : ℝ}

theorem MultipletChart.in_band (v : V) (e : ℝ) :
    compressed (J.cut e) (C.full v e) = C.full v e := by
  have h (p : Bool) : J.cut e * C.part p e v * J.cut e = C.part p e v :=
    physicalPoint_nested (Z.fields.form (C.label p v)) le_rfl 0
  rw [C.split,compressed,mul_add,add_mul,h,h]

theorem MultipletChart.shift (he : 0 ≤ e) (v : V) (x : Momentum) :
    Z.shell.shift e x (C.full v e) = J.transport x (C.full v e) :=
  Z.shell_shift he (C.in_band v e) x

def translationSlot (A : H →L[ℂ] H) : Module.End ℂ (H →L[ℂ] H) :=
  Complex.I • (LinearMap.mulRight ℂ A - LinearMap.mulLeft ℂ A)

theorem MultipletChart.ray_action (he : 0 ≤ e) (v : V) (u : WeylPair) :
    C.full (F.rightHook.direction v u (conj u)) e =
      translationAction (J.rayMoment e u) (C.full v e) := by
  change _ = translationSlot (C.full v e) (J.rayMoment e u)
  have h (i j : Fin 2) : C.full (F.deriv i j v) e =
      translationSlot (C.full v e) (J.pauli e i j) :=
    C.full_deriv he i j v
  simp only [HookFrame.direction,PointMultiplet.rightHook,spinColumn,LinearMap.coe_mk,
    AddHom.coe_mk,JointSpectrum.rayMoment,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,h]

theorem MultipletChart.line (he : 0 ≤ e) (v : V) (u : WeylPair) (x : Momentum) :
    HasLineDerivAt ℝ (fun y => Z.shell.shift e y (C.full v e))
      (Z.shell.shift e x (C.full (F.rightHook.direction v u (conj u)) e)) x (spinRay u) := by
  simp_rw [C.shift he,C.ray_action he]
  exact J.ray_derivative e u x (C.in_band v e)

#print axioms XuGap.MultipletChart.in_band
#print axioms XuGap.MultipletChart.shift
#print axioms XuGap.MultipletChart.ray_action
#print axioms XuGap.MultipletChart.line

end XuGap
