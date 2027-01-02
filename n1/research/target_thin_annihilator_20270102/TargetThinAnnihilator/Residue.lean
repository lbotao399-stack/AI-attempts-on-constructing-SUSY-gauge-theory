import TargetThinAnnihilator.Ball

/-! Unweight the fully occupied part after extraction. Only coordinates in the ball are filtered. The Gaussian factors use the whole lattice. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {t : ℕ} {x : Lattice N} {U : Links N}
def residue (t : ℕ) (x : Lattice N) (U : Links N) :
    Grassmann N →ₗ[ℂ] Grassmann N :=
  (LinearMap.mul ℂ _ (gaussianOn (-(charge N * dirac U)))).comp (extract t x U)

theorem residue_apply (A : Grassmann N) :
    residue t x U A = gaussianOn (-(charge N * dirac U)) * extract t x U A := rfl

theorem retwist {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    gaussianOn M * gaussianOn (-M) = 1 := by
  simpa only [neg_neg] using untwist (-M)

theorem weighted_residue (A : Grassmann N) :
    gaussianOn (charge N * dirac U) * residue t x U A = extract t x U A := by
  rw [residue_apply, ← mul_assoc, retwist, one_mul]

theorem extract_residue (A : Grassmann N) :
    extract t x U (residue t x U A) = extract t x U A := by
  rw [extract_apply, weighted_residue, extract_apply, full_full]

theorem project (A : Grassmann N) :
    residue t x U (residue t x U A) = residue t x U A := by
  rw [residue_apply, extract_residue]
  rfl

theorem classify (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0) (A B : Grassmann N) :
    A - B ∈ equationSpace t x U ↔ residue t x U A = residue t x U B := by
  rw [exact_equal hc hu]
  constructor
  · intro e
    rw [residue_apply, residue_apply, e]
  · intro e
    rw [← weighted_residue, ← weighted_residue B, e]

theorem remainder (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0) (A : Grassmann N) :
    A - residue t x U A ∈ equationSpace t x U := by
  rw [exact_equal hc hu, extract_residue]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.residue
#print axioms TargetThinAnnihilator.residue_apply
#print axioms TargetThinAnnihilator.retwist
#print axioms TargetThinAnnihilator.weighted_residue
#print axioms TargetThinAnnihilator.extract_residue
#print axioms TargetThinAnnihilator.project
#print axioms TargetThinAnnihilator.classify
#print axioms TargetThinAnnihilator.remainder
