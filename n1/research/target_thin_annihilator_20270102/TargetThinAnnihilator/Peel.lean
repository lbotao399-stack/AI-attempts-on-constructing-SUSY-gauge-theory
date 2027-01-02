import TargetThinAnnihilator.Multiple

/-! Remove the first marked insertion, keeping an arbitrary prefix and suffix. Its coupling to later blocks remains in the prefix until their own excisions. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
theorem peel (M : Matrix n n ℂ) (s : List n) (L Y W : Grass n) :
    berezinOn (gaussianOn M * (L * (piece M s Y * W))) =
      berezinOn (gaussianOn (strip s M) *
        ((gaussianOn (M - strip s M) * (excise s L * Y)) * excise s W)) := by
  have h : gaussianOn (strip s M) * gaussianOn (M - strip s M) = gaussianOn M := by
    rw [← gauss_sum, add_sub_cancel]
  rw [← mul_assoc, ← gauss_swap, mul_assoc L, ← mul_assoc (gaussianOn M), unpiece,
    full_middle]
  simp only [mul_assoc]
  rw [← mul_assoc (gaussianOn (strip s M)), h, ← mul_assoc (excise s L), gauss_swap, mul_assoc]

omit [Fintype n] [DecidableEq n] in
theorem region_cons (i : α) (w : List α) :
    region S (i :: w) = S i ++ region S w := rfl

theorem processed_cons (M : Matrix n n ℂ) (i : α) (w : List α) :
    processed S F M (i :: w) = piece M (S i) (F i) * processed S F M w := rfl

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.peel
#print axioms TargetThinAnnihilator.region_cons
#print axioms TargetThinAnnihilator.processed_cons
