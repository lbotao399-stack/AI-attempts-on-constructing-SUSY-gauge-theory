import TargetThinAnnihilator.Criterion
import TargetThinAnnihilator.Fixed

/-! A direct coefficient test for one field. It keeps precisely the fully occupied local coordinates of the weighted reading. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {t : ℕ} {x : Lattice N} {U : Links N}
def ball (t : ℕ) (x : Lattice N) : List (Component N) :=
  (Finset.univ.filter fun i : Component N => distance i.1 x ≤ t).toList

theorem mem_ball {i : Component N} :
    i ∈ ball t x ↔ distance i.1 x ≤ t := by
  simp [ball]

theorem free_ball {W : Grassmann N} :
    freeOf (ball t x) W ↔ outside t x W := by
  constructor
  · intro h i hi j hj _
    exact h j (mem_ball.mpr (by rwa [hj]))
  · intro h j hj
    exact h j (mem_ball.mp hj) j rfl rfl

def extract (t : ℕ) (x : Lattice N) (U : Links N) :
    Grassmann N →ₗ[ℂ] Grassmann N :=
  (full (ball t x)).comp (LinearMap.mul ℂ _ (gaussianOn (charge N * dirac U)))

theorem extract_apply (A : Grassmann N) :
    extract t x U A = full (ball t x) (gaussianOn (charge N * dirac U) * A) := rfl

theorem exact_zero (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0) (A : Grassmann N) :
    A ∈ equationSpace t x U ↔ extract t x U A = 0 := by
  rw [equation_iff hc hu, extract_apply, full_zero]
  apply forall_congr'
  intro W
  rw [free_ball, mul_assoc]

theorem exact_equal (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0) (A B : Grassmann N) :
    A - B ∈ equationSpace t x U ↔ extract t x U A = extract t x U B := by
  rw [exact_zero hc hu, map_sub, sub_eq_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.ball
#print axioms TargetThinAnnihilator.mem_ball
#print axioms TargetThinAnnihilator.free_ball
#print axioms TargetThinAnnihilator.extract
#print axioms TargetThinAnnihilator.extract_apply
#print axioms TargetThinAnnihilator.exact_zero
#print axioms TargetThinAnnihilator.exact_equal
