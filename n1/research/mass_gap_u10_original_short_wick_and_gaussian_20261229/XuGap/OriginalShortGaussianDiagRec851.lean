import XuGap.OriginalShortGaussianDiagWick851
import Mathlib.Tactic.FieldSimp
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
 (q:ι→ℝ)(hq:∀ i,0<q i)
def originalShortGaussianDiagRead851 (L:List ι):ℝ:=∏ i,originalShortGaussianOneMoment851 (q i) (L.count i)
/-- Diagonal moment read is the actual product Lebesgue integral, with
no normalization by a separately fitted moment scale. -/
theorem originalShortGaussianDiagRead_actual851 (L:List ι):
    ∫ z:ι→ℝ,originalShortGaussianDiagWord851 q L z=originalShortGaussianDiagRead851 q L:=
  originalShortGaussianDiagMoment851 q L
include hq in
/-- Actual coordinate Wick recursion: one next occurrence couples to
all equal-coordinate partner occurrences, with covariance q_i^-1.
Repeated positions are counted rather than discarded as a set. -/
theorem originalShortGaussianDiagRec851 (i:ι)(L:List ι):
    originalShortGaussianDiagRead851 q (i::L)=((L.count i:ℕ):ℝ)/(q i)*originalShortGaussianDiagRead851 q (L.erase i):=by
  let f:=fun j:ι=>originalShortGaussianOneMoment851 (q j) (L.count j)
  let f1:=fun j:ι=>originalShortGaussianOneMoment851 (q j) ((i::L).count j)
  let f2:=fun j:ι=>originalShortGaussianOneMoment851 (q j) ((L.erase i).count j)
  let S:=Finset.univ.erase i
  have h1:∏ j,f1 j=f1 i*∏ j∈S,f j:=by
    rw [←Finset.mul_prod_erase Finset.univ f1 (Finset.mem_univ i)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [f1,f,List.count_cons_of_ne (Finset.ne_of_mem_erase hj).symm]
  have h2:∏ j,f2 j=f2 i*∏ j∈S,f j:=by
    rw [←Finset.mul_prod_erase Finset.univ f2 (Finset.mem_univ i)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [f2,f,List.count_erase_of_ne (Finset.ne_of_mem_erase hj)]
  change (∏ j,f1 j)=_/ _*(∏ j,f2 j)
  rw [h1,h2,←mul_assoc]
  congr 1
  unfold f1 f2
  rw [List.count_cons_self,List.count_erase_self]
  cases h:L.count i with
  | zero=>simp [originalShortGaussianOneMean851]
  | succ n=>
    have hh:=originalShortGaussianOneRec851 (q i) (hq i) n
    have hn:(q i)≠0:=(hq i).ne'
    simp only [Nat.succ_sub_one,Nat.cast_succ]
    field_simp
    simpa [mul_comm,Nat.cast_succ,Nat.add_assoc] using hh
#print axioms originalShortGaussianDiagRead_actual851
#print axioms originalShortGaussianDiagRec851
end
end XuGap.NativeSchwartz
