import ProductBinding
import SchwartzGramContinuity

/-! Sesquilinearity of the literal canonical source Gram in its fixed-label
joint tests. This is algebra of the real reflection and exact Schwartz tensor,
not a new Gram carrier or a hypothesis of positivity. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap BigOperators InnerProductSpace ComplexConjugate
open Filter Step18.Canonical
namespace Step17Prep.JointDensity

private theorem reflected_add {k : ℕ} (axis : Fin 4) (u : ℝ) (f g : JointTest k) :
    reflectedTest axis u (f+g) = reflectedTest axis u f + reflectedTest axis u g := by
  ext x
  simp [reflectedTest_apply]

private theorem reflected_smul {k : ℕ} (axis : Fin 4) (u : ℝ) (c : ℂ) (f : JointTest k) :
    reflectedTest axis u (c • f) = star c • reflectedTest axis u f := by
  ext x
  simp [reflectedTest_apply,smul_eq_mul]

private theorem tensor_add_left {k l : ℕ} (f g : JointTest k) (h : JointTest l) :
    schwartzTensor (f+g) h = schwartzTensor f h + schwartzTensor g h := by
  ext x
  simp [schwartzTensor_apply,add_mul]

private theorem tensor_add_right {k l : ℕ} (f : JointTest k) (g h : JointTest l) :
    schwartzTensor f (g+h) = schwartzTensor f g + schwartzTensor f h := by
  ext x
  simp [schwartzTensor_apply,mul_add]

private theorem tensor_smul_left {k l : ℕ} (c : ℂ) (f : JointTest k) (g : JointTest l) :
    schwartzTensor (c•f) g = c • schwartzTensor f g := by
  ext x
  simp [schwartzTensor_apply,smul_eq_mul,mul_assoc]

private theorem tensor_smul_right {k l : ℕ} (c : ℂ) (f : JointTest k) (g : JointTest l) :
    schwartzTensor f (c•g) = c • schwartzTensor f g := by
  ext x
  simp [schwartzTensor_apply,smul_eq_mul,mul_left_comm]

/-- First argument is conjugate-linear, with the actual same source and
reflection (including the fixed spin matrix). -/
def gramLeft (S : Hierarchy) (axis : Fin 4) (u : ℝ) (v : Word)
    (k : ℕ) (a : Fin k → Paper.Field) : JointTest k →ₛₗ[starRingEnd ℂ] ℂ where
  toFun f := sourceGram S actualJointTensor targetLabelReflection axis u ⟨k,a,f⟩ v
  map_add' f g := by
    unfold sourceGram
    simp only [reflectionCoeff,actualJointTensor,reflected_add,tensor_add_left,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    unfold sourceGram
    simp only [reflectionCoeff,actualJointTensor,reflected_smul,tensor_smul_left,map_smul,starRingEnd_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- Second argument is complex linear, not conjugated. -/
def gramRight (S : Hierarchy) (axis : Fin 4) (u : ℝ) (w : Word)
    (k : ℕ) (a : Fin k → Paper.Field) : JointTest k →ₗ[ℂ] ℂ where
  toFun f := sourceGram S actualJointTensor targetLabelReflection axis u w ⟨k,a,f⟩
  map_add' f g := by
    unfold sourceGram
    simp only [actualJointTensor,tensor_add_right,map_add,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    unfold sourceGram
    simp only [actualJointTensor,tensor_smul_right,map_smul,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

@[simp] theorem gramLeft_apply (S : Hierarchy) (axis : Fin 4) (u : ℝ) (v : Word)
    (k : ℕ) (a : Fin k → Paper.Field) (f : JointTest k) :
    gramLeft S axis u v k a f = sourceGram S actualJointTensor targetLabelReflection axis u ⟨k,a,f⟩ v := rfl

@[simp] theorem gramRight_apply (S : Hierarchy) (axis : Fin 4) (u : ℝ) (w : Word)
    (k : ℕ) (a : Fin k → Paper.Field) (f : JointTest k) :
    gramRight S axis u w k a f = sourceGram S actualJointTensor targetLabelReflection axis u w ⟨k,a,f⟩ := rfl

#print axioms gramLeft
#print axioms gramRight
end Step17Prep.JointDensity
