import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Exact absolute summation of a genuine infinite cover of
numbered tensors, with fixed finite rooted or pinned output
roster. Every local tensor retains its weights; summability is
paid by a common cover majorant before the volume limit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {A X:Type}[Fintype X]

theorem rawTopNativeWeightedTensorTsum432(f:A→X→ℝ)(w:X→ℝ)(B:A→ℝ)
    (hw:∀x,0≤w x)(hB:Summable B)(hB0:∀a,0≤B a)
    (hf:∀x,Summable (fun a=>|f a x|))
    (hCap:∀a,∑x:X,w x*|f a x|≤B a):
    ∑x:X,w x*|∑'a,f a x|≤∑'a,B a:=by
  classical
  have hAbs(x:X):Summable (fun a=>w x*|f a x|):=(hf x).mul_left (w x)
  have hsum:Summable (fun a=>∑x:X,w x*|f a x|):=
    (hasSum_sum (s:=Finset.univ) (fun x _=>(hAbs x).hasSum)).summable
  have hPoint(x:X):w x*|∑'a,f a x|≤∑'a,w x*|f a x|:=by
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (hw x)
    have hfn:Summable (fun a=>‖f a x‖):=by simpa only [Real.norm_eq_abs] using hf x
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfn
  refine (Finset.sum_le_sum (fun x _=>hPoint x)).trans ?_
  rw [←Summable.tsum_finsetSum (fun x _=>hAbs x)]
  exact hsum.tsum_le_tsum hCap hB
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeightedTensorTsum432
