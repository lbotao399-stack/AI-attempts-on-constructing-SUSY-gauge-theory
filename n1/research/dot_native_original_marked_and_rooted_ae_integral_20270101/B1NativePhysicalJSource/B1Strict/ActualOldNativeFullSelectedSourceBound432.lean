import ActualOldNativeSelectedGramBindingUnified432
import Mathlib.Tactic
/-! Actual original j is the whole selected L^T f with the SAME active
mask and frozen offset, not a newly fitted mean vector. -/
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open scoped BigOperators
noncomputable section
variable {G I R:Type}[Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeFullSelectedSourceBound432(w:Windows I G)(A:Rows G R)
    (B F:ℝ)(hB:0≤B)(hF:0≤F)(hCol:∀q,∑r:R,|A.L r q|≤B)
    (hFcap:∀r,|A.f r|≤F)(q:G):
    |fullSelectedSource w A q|≤B*F:=by
  have hcoeff(r:R):|w.coeff A r q|≤|A.L r q|:=by
    unfold Windows.coeff
    split_ifs <;> simp
  unfold fullSelectedSource
  calc
    _≤∑r:R,|w.coeff A r q*A.f r|:=Finset.abs_sum_le_sum_abs ..
    _≤∑r:R,|A.L r q| *F:=by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul]
      exact mul_le_mul (hcoeff r) (hFcap r) (abs_nonneg _) (abs_nonneg _)
    _=(∑r:R,|A.L r q|)*F:=by rw [Finset.sum_mul]
    _≤B*F:=mul_le_mul_of_nonneg_right (hCol q) hF
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFullSelectedSourceBound432
