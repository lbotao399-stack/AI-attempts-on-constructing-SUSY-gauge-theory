import GoT.Defs

/-!
# The alternating improvement in its first two indices
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem switch_lc (i j k l : Fin 4) : lc i j k l = -lc j i k l := by
  let a := Matrix.of fun m n : Fin 4 => if ![i,j,k,l] m = n then (1 : ℂ) else 0
  have q : (Matrix.of fun m n : Fin 4 => if ![j,i,k,l] m = n then (1 : ℂ) else 0) =
      a.submatrix (Equiv.swap 0 1) id := by
    ext m n
    fin_cases m <;> rfl
  unfold lc
  rw [q, Matrix.det_permute, Equiv.Perm.sign_swap (by decide : (0:Fin 4) ≠ 1)]
  simp [a]

theorem curl_skew (T : Theory) (i j : Fin 4) : T.C3 i j = -T.C3 j i := by
  unfold C3
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [switch_lc i j, neg_smul]

theorem curl_diag (T : Theory) (i : Fin 4) : T.C3 i i = 0 := by
  have e : T.C3 i i + T.C3 i i = 0 := eq_neg_iff_add_eq_zero.mp (curl_skew T i i)
  rw [← two_smul ℂ] at e
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

#print axioms TraceBalance.switch_lc
#print axioms TraceBalance.curl_skew
#print axioms TraceBalance.curl_diag
end TraceBalance
