import TargetThinGluino.External
import TargetThinGluino.Move
import TargetThinGluino.Prefix

/-! Ordered centered letters without the common unit phase. Auxiliary contractions may only remove original positions. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
def centers (w : List n) := (w.map center).prod

omit [Fintype n] in
theorem centers_cons (i : n) (w : List n) :
    centers (i :: w) = center i * centers w := by simp [centers]

omit [Fintype n] in
theorem centers_append (u v : List n) :
    centers (u ++ v) = centers u * centers v := by simp [centers]

omit [Fintype n] in
theorem centers_snoc (u : List n) (i : n) :
    centers (u ++ [i]) = centers u * center i := by simp [centers]

theorem slide (i : n) (w : List n) :
    left i * centers w = ((-1:ℂ)^w.length) • (centers w * left i) := by
  induction w with
  | nil => simp [centers]
  | cons j w ih =>
    have hm : left i * center j = -(center j * left i) := gen_center (Sum.inl i) j
    rw [centers_cons, ← mul_assoc, hm, neg_mul, mul_assoc, ih, mul_smul_comm,
      List.length_cons, pow_succ, mul_neg_one, neg_smul, mul_assoc]

omit [Fintype n] in
theorem phase (w : List n) :
    (w.map X).prod = ((-Complex.I)^w.length) • centers w := by
  induction w with
  | nil => simp [centers]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih, X, centers_cons, smul_mul_assoc, mul_smul_comm,
      smul_smul, List.length_cons, pow_succ']

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.centers
#print axioms TargetThinAnnihilator.centers_cons
#print axioms TargetThinAnnihilator.centers_append
#print axioms TargetThinAnnihilator.centers_snoc
#print axioms TargetThinAnnihilator.slide
#print axioms TargetThinAnnihilator.phase
