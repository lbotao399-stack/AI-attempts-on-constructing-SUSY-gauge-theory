import D4Bridge.DoublingSpin
import D4Bridge.SpinContinuity
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! The upper shear parameter is an open quotient of its full inverse image in the physical group. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}

variable (B : SpinKinematics Z.action)

def shearGroup : Subgroup Λ where
  carrier := {g | B.matrix g (spinUnit 0) = spinUnit 0}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change B.matrix x (spinUnit 0) = _ at hx
    change B.matrix y (spinUnit 0) = _ at hy
    change B.matrix (x*y) (spinUnit 0) = _
    rw [map_mul,Module.End.mul_apply,hy,hx]
  inv_mem' := by
    intro x hx
    change B.matrix x (spinUnit 0) = _ at hx
    change B.matrix x⁻¹ (spinUnit 0) = _
    rw [← hx,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
    exact hx.symm

def shearParam (g : shearGroup B) := B.matrix g (spinUnit 1) 0

theorem param_matrix (g : shearGroup B) : B.matrix g = upperSpin (shearParam B g) := by
  obtain ⟨z,h⟩ := upper_of_first (B.proper g) g.property
  have e : shearParam B g = z := by
    rw [shearParam,h,upper_second]
    simp [spinUnit,Pi.single_apply]
  rwa [e]

def shearProjection : shearGroup B →* Multiplicative ℂ where
  toFun g := Multiplicative.ofAdd (shearParam B g)
  map_one' := by
    change B.matrix 1 (spinUnit 1) 0 = (0:ℂ)
    simp [spinUnit,Pi.single_apply]
  map_mul' g h := by
    change B.matrix ((g:Λ)*h) (spinUnit 1) 0 = shearParam B g + shearParam B h
    rw [map_mul,param_matrix B g,param_matrix B h,← upper_product,upper_second]
    simp [spinUnit,Pi.single_apply]

theorem param_surjective : Function.Surjective (shearParam B) := by
  intro z
  refine ⟨⟨upperLift B z,show B.matrix _ (spinUnit 0) = spinUnit 0 by
    rw [upper_matrix,upper_first]⟩,?_⟩
  change B.matrix (upperLift B z) (spinUnit 1) 0 = z
  rw [upper_matrix,upper_second]
  simp [spinUnit,Pi.single_apply]

variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem param_quotient : Topology.IsQuotientMap (shearParam B) := by
  have cl : IsClosed (shearGroup B : Set Λ) :=
    isClosed_eq (matrix_continuous B (spinUnit 0)) continuous_const
  letI : SigmaCompactSpace (shearGroup B) := cl.sigmaCompactSpace
  have c : Continuous (shearParam B) :=
    (continuous_apply 0).comp ((matrix_continuous B (spinUnit 1)).comp continuous_subtype_val)
  have o : IsOpenMap (shearParam B) :=
    (shearProjection B).isOpenMap_of_sigmaCompact (param_surjective B) c
  exact o.isQuotientMap c (param_surjective B)

#print axioms XuGap.NativeSchwartz.shearGroup
#print axioms XuGap.NativeSchwartz.shearParam
#print axioms XuGap.NativeSchwartz.param_matrix
#print axioms XuGap.NativeSchwartz.shearProjection
#print axioms XuGap.NativeSchwartz.param_surjective
#print axioms XuGap.NativeSchwartz.param_quotient
end XuGap.NativeSchwartz
