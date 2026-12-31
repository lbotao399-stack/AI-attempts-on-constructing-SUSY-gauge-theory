import XuGap.ContinuumSector
import XuGap.HookDirections
import XuGap.HookVariation
import XuGap.PolarRead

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
    {F : PointMultiplet X.fields.susy V τ}
    {E : ℝ}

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

end XuGap
