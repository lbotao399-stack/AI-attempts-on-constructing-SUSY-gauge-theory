import TargetThinAnnihilator.Strip
import TargetThinAnnihilator.Residue

/-! The Gaussian remaining after two blocks have been treated separately. The definition permits overlapping blocks. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
def sever (s t : List n) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  strip t B + strip t (strip s (-B)) + strip s B

omit [Fintype n] in
theorem sever_entry (s t : List n) (B : Matrix n n ℂ) (i j : n) :
    sever s t B i j =
      if (i ∈ s ∨ j ∈ s) ∧ (i ∈ t ∨ j ∈ t) then 0 else B i j := by
  by_cases hs : i ∈ s ∨ j ∈ s <;> by_cases ht : i ∈ t ∨ j ∈ t <;>
    simp only [sever, strip, Matrix.add_apply, Matrix.neg_apply, hs, ht] <;> simp

omit [Fintype n] in
theorem sever_comm (s t : List n) (B : Matrix n n ℂ) : sever s t B = sever t s B := by
  ext i j
  simp only [sever_entry, and_comm]

theorem gauss_sum (B C : Matrix n n ℂ) :
    gaussianOn (B + C) = gaussianOn B * gaussianOn C := by
  change grassExp (form (B+C)) = grassExp (form B) * grassExp (form C)
  rw [form_add, Paper.exp_add (form_even B) (form_even C) (form_body B) (form_body C)]

theorem gauss_swap (Y : Grass n) (B : Matrix n n ℂ) :
    Y * gaussianOn B = gaussianOn B * Y :=
  Subalgebra.mem_center_iff.mp (exp_central (form_even B)) Y

def piece (B : Matrix n n ℂ) (s : List n) (Y : Grass n) : Grass n :=
  gaussianOn (-B) * full s (gaussianOn B * Y)

theorem unpiece (B : Matrix n n ℂ) (s : List n) (Y : Grass n) :
    gaussianOn B * piece B s Y = full s (gaussianOn B * Y) := by
  rw [piece, ← mul_assoc, retwist, one_mul]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.sever
#print axioms TargetThinAnnihilator.sever_entry
#print axioms TargetThinAnnihilator.sever_comm
#print axioms TargetThinAnnihilator.gauss_sum
#print axioms TargetThinAnnihilator.gauss_swap
#print axioms TargetThinAnnihilator.piece
#print axioms TargetThinAnnihilator.unpiece
