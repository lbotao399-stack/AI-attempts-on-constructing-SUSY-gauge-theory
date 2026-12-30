import Step08PathDerivative
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- Signed infinitesimal field for the actual directed link, in its starting frame. -/
def pathStepGenerator (U : GaugeField N) (A : LinkField N) (x : Lattice N) (s : Step) : Two :=
  if s.2 then linkMatrix A (x,s.1)
  else -turn ((U (x-unitStep s.1,s.1))⁻¹) (linkMatrix A (x-unitStep s.1,s.1))

lemma stepGenerator_eq (U : GaugeField N) (A : LinkField N) (x : Lattice N) (s : Step) :
    pathStepDifferential U A x s = (I • pathStepGenerator U A x s) * (pathStep U x s).val := by
  obtain ⟨i,d⟩ := s
  cases d
  · simp only [pathStepDifferential,pathStepGenerator,pathStep,Bool.false_eq_true,if_false,turn,smul_neg]
    let g : SU2 := (U (x-unitStep i,i))⁻¹
    let Y : Two := linkMatrix A (x-unitStep i,i)
    change g.val*(-(I • Y)) = -(I • (g.val*Y*star g.val))*g.val
    rw [mul_neg,neg_mul]
    congr 1
    calc g.val*(I • Y) = I • (g.val*Y) := by rw [mul_smul_comm]
      _ = (I • (g.val*Y*star g.val))*g.val := by
        rw [smul_mul_assoc,mul_assoc (g.val*Y) (star g.val) g.val,su_left,mul_one]
  · simp [pathStepDifferential,pathStepGenerator,pathStep]

/-- Actual transported sum of signed path generators. -/
def pathGenerator (U : GaugeField N) (A : LinkField N) (x : Lattice N) : List Step → Two
  | [] => 0
  | s::w => pathStepGenerator U A x s + turn (pathStep U x s) (pathGenerator U A (move x s) w)

theorem pathDifferential_eq_generator (U : GaugeField N) (A : LinkField N) (w : List Step) : ∀ x : Lattice N,
    pathDifferential U A x w = (I • pathGenerator U A x w) * (transport U x w).val := by
  induction w with
  | nil => intro x; simp [pathDifferential,pathGenerator,transport]
  | cons s w ih =>
    intro x
    rw [pathDifferential,stepGenerator_eq,ih,pathGenerator]
    let g := pathStep U x s
    let W := transport U (move x s) w
    let X := pathStepGenerator U A x s
    let Y := pathGenerator U A (move x s) w
    change (I • X)*g.val*W.val + g.val*((I • Y)*W.val) = (I • (X + turn g Y))*(g.val*W.val)
    rw [smul_add,add_mul,turn]
    congr 1
    · simp [mul_assoc]
    · calc g.val*((I • Y)*W.val) = (I • (g.val*Y))*W.val := by rw [← mul_assoc,mul_smul_comm]
        _ = (I • (g.val*Y*star g.val))*(g.val*W.val) := by
          rw [smul_mul_assoc,smul_mul_assoc,← mul_assoc ((g.val*Y)*star g.val) g.val W.val,
            mul_assoc (g.val*Y) (star g.val) g.val,su_left,mul_one]

/-- The crossing sum derivative uses all literal path generators, not a line-only approximation. -/
theorem crossing_sum_derivative_generators {N : ℕ+} (U : GaugeField (N*3*2)) (A : LinkField (N*3*2))
    (y : Lattice (N*2)) (i : Fin 4) :
    HasDerivAt (fun t => crossingSum (bend A t U) y i)
      (∑ d : Fin 4 → Fin 3, (I • pathGenerator U A (centerSite y) (crossing i d)) * (transport U (centerSite y) (crossing i d)).val) 0 := by
  simpa only [pathDifferential_eq_generator] using crossing_sum_derivative U A y i
end
end Paper
#print axioms Paper.stepGenerator_eq
#print axioms Paper.pathDifferential_eq_generator
#print axioms Paper.crossing_sum_derivative_generators
