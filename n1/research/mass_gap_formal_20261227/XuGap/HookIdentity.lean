import XuGap.HookVariation

/-!
# The real coefficient from both mixed variations, with the descent phase retained
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem HookFrame.stress_eval (F : HookFrame V) (T : SpinStress V) (x i b : Fin 2)
    (z : WeylPair) :
    hookEval (F.stress T) x i b z = F.p x z (stressEval T i b z) := by
  simp only [hookEval,HookFrame.stress,HookFrame.p,spinCube,stressEval,spinEval,
    Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

theorem HookFrame.axial_eval (F : HookFrame V) (x i b : Fin 2) (z : WeylPair) :
    hookEval F.axial x i b z = F.p x z (F.p i z (F.j b z)) := by
  simp only [hookEval,HookFrame.axial,HookFrame.p,spinCube,HookFrame.j,spinEval,
    Fin.sum_univ_two,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

theorem HookFrame.StressIdentity.curl_tensor {F : HookFrame V} {T : SpinStress V}
    {a c l : ℂ} (h : F.StressIdentity T a) (hc : 2*a*c*l = 3/2)
    (b : Fin 2) (z : WeylPair) :
    F.Q b (F.currentCurl z) =
      a • hookRead (hookProject (hookRaw (F.stress T) F.axial c l)) b z := by
  rw [h.variation,hookRead_project,hookRaw_read,hookRead_eval,F.stress_eval,F.stress_eval,
    F.axial_eval,F.axial_eval,smul_add,smul_smul,show a*(2*c*l) = 3/2 by rw [← hc]; ring]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} {τ : Type*}

structure StressPair (F : PointMultiplet S V τ) (T : SpinStress V) (κ : ℝ) : Prop where
  nonzero : κ ≠ 0
  first : F.rightHook.StressIdentity T (Complex.I * κ)
  other : F.leftHook.StressIdentity (fun x y => T x.swap y.swap) (-(Complex.I * κ))

variable {F : PointMultiplet S V τ} {T : SpinStress V} {κ : ℝ} {l : ℂ}

theorem StressPair.components (h : StressPair F T κ) (hl : l = Complex.I ∨ l = -Complex.I)
    (b : Fin 2) (z : WeylPair) :
    F.Q b (F.rightHook.currentCurl z) =
      (Complex.I * κ) • hookRead (F.tensor T κ l) b z ∧
    F.bar b (F.leftHook.currentCurl z) =
      (-(Complex.I * κ)) • hookRead (hookFlip (F.tensor T κ l)) b z := by
  have m := hookCoeff_scale h.nonzero hl
  refine ⟨h.first.curl_tensor (by rw [← m]; ring) b z,?_⟩
  rw [F.tensor_left]
  exact h.other.curl_tensor (by rw [← m]; ring) b z

#print axioms XuGap.HookFrame.stress_eval
#print axioms XuGap.HookFrame.axial_eval
#print axioms XuGap.HookFrame.StressIdentity.curl_tensor
#print axioms XuGap.StressPair.components

end XuGap
