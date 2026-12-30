import OrderedMass.Vacuum

/-! Polynomial continuation as a linear functional of the unsplit observable. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]

def reading (β b : ℝ) (A : Good n) : ℂ[X] :=
  extend β b (jet_const A.2)

theorem reading_real (β b : ℝ) (A : Good n) (t : ℝ) :
    (reading β b A).eval (t : ℂ) = integral (n := n) β b A.1 t :=
  extend_real β b (jet_const A.2) t

theorem reading_add (β b : ℝ) (A B : Good n) :
    reading β b (A+B) = reading β b A + reading β b B := by
  refine rigid (reading_real β b (A+B)) ?_
  intro t
  rw [eval_add, reading_real, reading_real]
  simp only [integral, Submodule.coe_add, Pi.add_apply, map_add, mul_add]
  rw [integral_add (good_integrable β (t*b) A.2) (good_integrable β (t*b) B.2)]

theorem reading_smul (β b : ℝ) (c : ℂ) (A : Good n) :
    reading β b (c • A) = c • reading β b A := by
  refine rigid (reading_real β b (c • A)) ?_
  intro t
  rw [eval_smul, reading_real]
  simp only [integral, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, smul_eq_mul,
    mul_left_comm]
  rw [integral_const_mul]

def functional (n : ℕ) [NeZero n] (β b : ℝ) : Good n →ₗ[ℂ] ℂ[X] where
  toFun := reading β b
  map_add' := reading_add β b
  map_smul' := reading_smul β b

def lift (n : ℕ) [NeZero n] (β b : ℝ) (s : ℂ) : Good n →ₗ[ℂ] ℂ :=
  (Polynomial.aeval s).toLinearMap.comp (functional n β b)

theorem lift_apply (β b : ℝ) (s : ℂ) (A : Good n) :
    lift n β b s A = (reading β b A).eval s := by
  change Polynomial.aeval s (reading β b A) = _
  rfl

#print axioms OrderedMass.reading
#print axioms OrderedMass.reading_real
#print axioms OrderedMass.reading_add
#print axioms OrderedMass.reading_smul
#print axioms OrderedMass.functional
#print axioms OrderedMass.lift
#print axioms OrderedMass.lift_apply

end OrderedMass
end
