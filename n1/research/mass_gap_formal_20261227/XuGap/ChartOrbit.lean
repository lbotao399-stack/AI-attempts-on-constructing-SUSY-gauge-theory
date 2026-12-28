import XuGap.ChartCharges

/-!
# The two compressed current orbits

The spinor coordinates and normalization are fixed by the two
Ferrara–Zumino equations. The same physical translations work in
both orientations after reflection of the second spatial axis.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}


def HookFrame.currentForm (R : HookFrame V) : SpinForm V :=
  spinColumn fun i => spinColumn fun j => spinColumn fun k => R.bar j (R.J i k)

theorem HookFrame.currentForm_diag (R : HookFrame V) (i : Fin 2) (z : WeylPair) :
    R.currentForm (spinUnit i) z z = R.q z (R.j i z) := by
  rw [HookFrame.currentForm,spinColumn_unit]
  simp only [HookFrame.q,HookFrame.j,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,
    spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add]
  module

variable (C : MultipletChart Z F)

def MultipletChart.current (R : HookFrame V) (c : ℂ) : CompressedSpinor H :=
  R.currentForm.post (c • C.full)

def MultipletChart.primary : CompressedSpinor H :=
  C.current F.rightHook (-1/(2*F.cX))

def MultipletChart.secondary : CompressedSpinor H :=
  C.current F.leftHook (-1/(2*conj F.cX))

theorem MultipletChart.anomaly_nonzero (D : MultipletChart Z F) : F.cX ≠ 0 := by
  rw [← F.common (D.test 0).1]
  exact (F.fz _).nonzero

theorem MultipletChart.current_diag (R : HookFrame V) (c : ℂ) (i : Fin 2) (z : WeylPair) :
    C.current R c (spinUnit i) z z = c • C.full (R.q z (R.j i z)) := by
  rw [current,SpinForm.post_apply,R.currentForm_diag,LinearMap.smul_apply]

theorem MultipletChart.right_orbit :
    HookOrbit F.rightHook Z.shell C.full C.primary
      (Z.fields.susy.bandQ Z.energy) (-1/(2*F.cX)) := by
  refine ⟨?_,C.current_diag _ _,fun _ he _ => C.line he.le,
    fun _ he _ => C.right_charge he.le⟩
  simp [C.anomaly_nonzero]

theorem MultipletChart.left_orbit :
    HookOrbit F.leftHook Z.shell.reflect C.full C.secondary
      (Z.fields.susy.bandBar Z.energy) (-1/(2*conj F.cX)) :=
  C.right_orbit.other C.anomaly_nonzero (C.current_diag _ _)
    (fun _ he _ => C.left_charge he.le)

theorem MultipletChart.current_in_band (R : HookFrame V) (c : ℂ)
    (u : WeylPair) (e : ℝ) :
    compressed (J.cut e) (onRay (C.current R c) u e) = onRay (C.current R c) u e := by
  let v := onRay R.currentForm u
  change J.cut e * (c • C.full v e) * J.cut e = c • C.full v e
  rw [mul_smul_comm,smul_mul_assoc]
  exact congrArg (fun A : H →L[ℂ] H => c • A) (C.in_band v e)

theorem MultipletChart.right_band (u : WeylPair) :
    Z.shell.Carries (Z.shell.orbit C.primary u) :=
  (Z.shell_agrees.outer (A := onRay C.primary u) (fun e _ _ =>
    C.current_in_band _ _ u e)).1

#print axioms XuGap.HookFrame.currentForm_diag
#print axioms XuGap.MultipletChart.anomaly_nonzero
#print axioms XuGap.MultipletChart.current_diag
#print axioms XuGap.MultipletChart.right_orbit
#print axioms XuGap.MultipletChart.left_orbit
#print axioms XuGap.MultipletChart.current_in_band
#print axioms XuGap.MultipletChart.right_band

end XuGap
