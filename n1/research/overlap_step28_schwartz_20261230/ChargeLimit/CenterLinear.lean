import ChargeLimit.CenterRow
import ChargeLimit.CenterSupport

/-! One linear equation row contracts against an external polynomial
only through the columns of D meeting external support. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

variable {k : ℕ} {y : Fin k → Lattice N}

def linearCross (D : FieldOp N) (i : Component N) (X : Grassmann N) :=
  ∑ q, D i q • delta q X

theorem linear (D : FieldOp N) (i : Component N) (A : Grassmann N) :
    convertRaw N (A * row D i) =
      convertRaw N A * row D i + linearCross D i (convertRaw N A) := by
  simp only [row,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,insert,append_eq,
    smul_add,Finset.sum_add_distrib,linearCross]

lemma row_convert (D : FieldOp N) (i : Component N) :
    convertRaw N (row D i) = row D i := by simp only [row,map_sum,map_smul,single]

theorem linear_restricted (D : FieldOp N) (i : Component N) (hc : confined y X) :
    linearCross D i X = ∑ q ∈ slots y, D i q • delta q X := by
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro q _ h
  rw [hc.quiet ((outside_iff q).mp h),smul_zero]

end ChargeLimit.Center
