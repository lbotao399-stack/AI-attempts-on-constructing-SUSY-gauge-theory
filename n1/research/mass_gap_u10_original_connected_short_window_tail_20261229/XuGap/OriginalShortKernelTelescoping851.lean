import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
/-- Each pair is the same original physical full and windowed kernel
at one occurrence, not new independently chosen entries. Enumerate
one changed occurrence with full later and windowed earlier entries. -/
def originalShortKernelDifferenceTerms851 : List (ℝ×ℝ)→List ℝ
| []=>[]
| p::L=> ((p.1-p.2)*(L.map Prod.fst).prod)::
          (originalShortKernelDifferenceTerms851 L).map (p.2*·)
theorem originalShortSumMul851 (a:ℝ)(L:List ℝ): (L.map (a*·)).sum=a*L.sum:=by
  induction L with
  | nil=>simp
  | cons x L ih=>simp only [List.map_cons,List.sum_cons,ih];ring
theorem originalShortKernelTelescoping851 (L:List (ℝ×ℝ)):
    (L.map Prod.fst).prod-(L.map Prod.snd).prod=
      (originalShortKernelDifferenceTerms851 L).sum:=by
  induction L with
  | nil=>simp [originalShortKernelDifferenceTerms851]
  | cons p L ih=>
    simp only [List.map_cons,List.prod_cons,originalShortKernelDifferenceTerms851,List.sum_cons,originalShortSumMul851]
    rw [←ih]
    ring
@[simp] theorem originalShortKernelDifferenceCount851 (L:List (ℝ×ℝ)):
    (originalShortKernelDifferenceTerms851 L).length=L.length:=by
  induction L with
  | nil=>rfl
  | cons p L ih=>simp [originalShortKernelDifferenceTerms851,ih]
#print axioms originalShortKernelTelescoping851
#print axioms originalShortKernelDifferenceCount851
end XuGap.NativeSchwartz
