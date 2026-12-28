import XuGap.MultipletTransport
import XuGap.HookBound

/-!
# The normalized chiral currents on all physical energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

def HookFrame.polarCurrent (B : HookFrame V) (r : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (c : ℂ) : CompressedSpinor H :=
  spinColumn (fun i => spinColumn (fun j => spinColumn (fun k => c • r (B.bar j (B.J i k)))))

omit [CompleteSpace H] in
theorem HookFrame.polarCurrent_eq (B : HookFrame V) (r : V →ₗ[ℂ] ℝ → H →L[ℂ] H)
    (c : ℂ) (i : Fin 2) (z : WeylPair) :
    B.polarCurrent r c (spinUnit i) z z = c • r (B.q z (B.j i z)) := by
  rw [HookFrame.polarCurrent,spinColumn_unit]
  simp only [spinColumn,LinearMap.coe_mk,AddHom.coe_mk,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,HookFrame.q,HookFrame.j,map_add,map_smul]
  module

theorem PointMultiplet.right_odd (B : PointMultiplet X.fields.susy V τ)
    (z : WeylPair) (f : τ) : B.smear f false (B.rightHook.currentCurl z) = 0 := by
  have h (i : Fin 2) : B.smear f true (B.rightHook.j i z) = 0 := by
    simp [HookFrame.j,spinEval,PointMultiplet.rightHook,B.hJ]
  have k (i : Fin 2) : B.smear f false (B.rightHook.q z (B.rightHook.j i z)) = 0 := by
    unfold HookFrame.q spinEval
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    change _ • B.smear f false (B.bar 0 _) + _ • B.smear f false (B.bar 1 _) = _
    simp only [B.hbar,Bool.not_false,h,map_zero,smul_zero,add_zero]
  unfold HookFrame.currentCurl HookFrame.p spinEval
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
  have e (i j : Fin 2) (v : V) : B.smear f false (B.rightHook.d i j v) =
      X.fields.susy.deriv i j (B.smear f false v) := B.hd f false i j v
  simp only [e,k,map_zero,smul_zero,add_zero,sub_self]

theorem PointMultiplet.left_odd (B : PointMultiplet X.fields.susy V τ)
    (z : WeylPair) (f : τ) : B.smear f false (B.leftHook.currentCurl z) = 0 := by
  have h (i : Fin 2) : B.smear f true (B.leftHook.j i z) = 0 := by
    simp [HookFrame.j,spinEval,PointMultiplet.leftHook,B.hJ]
  have k (i : Fin 2) : B.smear f false (B.leftHook.q z (B.leftHook.j i z)) = 0 := by
    unfold HookFrame.q spinEval
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
    change _ • B.smear f false (B.Q 0 _) + _ • B.smear f false (B.Q 1 _) = _
    simp only [B.hQ,Bool.not_false,h,map_zero,smul_zero,add_zero]
  unfold HookFrame.currentCurl HookFrame.p spinEval
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_sub,map_smul]
  have e (i j : Fin 2) (v : V) : B.smear f false (B.leftHook.d i j v) =
      X.fields.susy.deriv j i (B.smear f false v) := B.hd f false j i v
  simp only [e,k,map_zero,smul_zero,add_zero,sub_self]

def MultipletLabels.rightCurrent : CompressedSpinor H :=
  F.rightHook.polarCurrent a.read (-1/(2*F.cX))

def MultipletLabels.leftCurrent : CompressedSpinor H :=
  F.leftHook.polarCurrent a.read (-1/(2*conj F.cX))

include a in
theorem MultipletLabels.anomaly : F.cX ≠ 0 := by
  rw [← F.common (a.tests 0)]
  exact (F.fz _).nonzero

#print axioms XuGap.HookFrame.polarCurrent_eq
#print axioms XuGap.PointMultiplet.right_odd
#print axioms XuGap.PointMultiplet.left_odd
#print axioms XuGap.MultipletLabels.anomaly

end XuGap
