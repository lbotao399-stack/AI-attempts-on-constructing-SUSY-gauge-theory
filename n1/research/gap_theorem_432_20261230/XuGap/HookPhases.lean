import XuGap.PointMultiplet

/-!
# Adjoint of the two odd actions on the common domain
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet G V τ}
    {X Y Z W : Module.End ℂ D}

theorem CoreAdjoint.add (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (X + Z) (Y + W) := by
  intro x y
  rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,h,k]

theorem CoreAdjoint.odd (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (gradedAction X true Z) (gradedAction Y true W) := by
  rw [gradedAction_odd,gradedAction_odd,add_comm (Y*W)]
  exact (h.mul k).add (k.mul h)

theorem CoreAdjoint.factor (h : CoreAdjoint X Y) (c : ℂ) :
    CoreAdjoint (c • X) (conj c • Y) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,h]

theorem CoreAdjoint.phased_pair {A B : Module.End ℂ D}
    (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) (l : CoreAdjoint A B) :
    CoreAdjoint (rotatedAction X true (rotatedAction Z false A))
      (rotatedAction Y true (rotatedAction W false B)) := by
  have a := (h.odd (k.even l)).factor Complex.I
  simp only [map_neg,Complex.conj_I,neg_smul,smul_neg,neg_neg] at a
  simp only [rotatedAction,LinearMap.smul_apply,map_smul,smul_smul,descentPhase_sq]
  exact a

end XuGap
