import LocalBounds.SlotPowers
import LocalBounds.SpinRotation
import XuGap.AngularLift
import Mathlib.MeasureTheory.Group.Integral
/-! A one-coordinate model for the single marked test in
AngularMotion.displacement. Its mean-zero evaluation is a
matrix coordinate on the Haar three-sphere. This is a model
of the projected equation, not a harmonic cutoff of physical
angular distributions. -/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

def Compose.markedEval (r : SU2) : ℂ := (r.val : Mat2) 0 0

theorem Compose.marked_integral (μ : Measure SU2) [μ.IsMulLeftInvariant] :
    (∫ r, markedEval r ∂μ) = 0 := by
  have mem : spinCenter ∈ rotationGroup := by
    change (spinCenter : Mat2)ᴴ = (↑(spinCenter⁻¹ : SL2) : Mat2)
    rw [Matrix.SpecialLinearGroup.coe_inv]
    change (-(1 : Mat2))ᴴ = (-(1 : Mat2)).adjugate
    rw [Matrix.adjugate_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  let c : SU2 := ⟨spinCenter,mem⟩
  apply integral_eq_zero_of_mul_left_eq_neg (g:=c)
  intro r
  change (↑(spinCenter * r.val) : Mat2) 0 0 = -((r.val : Mat2) 0 0)
  rw [Matrix.SpecialLinearGroup.coe_mul]
  change (-(1 : Mat2) * (r.val : Mat2)) 0 0 = _
  rw [neg_mul,one_mul]
  rfl

theorem Compose.marked_continuous : Continuous markedEval := by
  have c : Continuous (fun r : SU2 => (r.val : Mat2)) :=
    spinMatrix.comp continuous_subtype_val
  exact (continuous_apply 0).comp ((continuous_apply 0).comp c)

def Compose.markedAngular : AngularExpansion SU2 ℂ ℂ where
  μ := rotation_haar.choose
  prob := rotation_haar.choose_spec.1
  ev := markedEval
  int := by
    letI := rotation_haar.choose_spec.1
    exact marked_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  zero := by
    letI := rotation_haar.choose_spec.2.1
    exact marked_integral _
  d := LinearMap.id
  arc := by
    intro r s
    let x := markedEval s - markedEval r
    refine ⟨fun t : ℝ => markedEval r + t • x,fun _ => x,by simp,by simp [x],?_⟩
    intro t
    simpa only [one_smul,LinearMap.id_apply] using
      (((hasDerivAt_id' t).smul_const x).const_add (markedEval r))

theorem Compose.marked_one : markedAngular.ev 1 = 1 := by
  change ((↑(1 : SL2) : Mat2) 0 0) = 1
  rw [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply_eq]

theorem Compose.marked_lift : markedAngular.lift 1 = 1 :=
  (markedAngular.evaluation 1).trans marked_one

#print axioms XuGap.Compose.marked_integral
#print axioms XuGap.Compose.marked_continuous
#print axioms XuGap.Compose.marked_one
#print axioms XuGap.Compose.marked_lift
end XuGap
