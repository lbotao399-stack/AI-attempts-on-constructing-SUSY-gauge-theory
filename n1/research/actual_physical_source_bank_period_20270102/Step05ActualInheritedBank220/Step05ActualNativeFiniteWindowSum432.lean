import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact finite window incidence sum with an actual injection,
separated from matrix elaboration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I W:Type}[Fintype I][Fintype W][DecidableEq I]

theorem rawTopNativeFiniteWindowImageSum432(e:W↪I)(g:I→ℝ):
    (∑w:W,g (e w))=∑i∈(Finset.univ:Finset W).image e,g i:=by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h=>e.injective h)]

theorem rawTopNativeFiniteWindowSplit432(e:W↪I)(g:I→ℝ):
    (∑i:I,g i)=(∑w:W,g (e w))+
      ∑i∈(Finset.univ:Finset I)\(Finset.univ.image e),g i:=by
  rw [rawTopNativeFiniteWindowImageSum432 e g,add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ ((Finset.univ:Finset W).image e))).symm

theorem rawTopNativeFiniteWindowSubsum432(e:W↪I)(g:I→ℝ)(h:∀i,0≤g i):
    (∑w:W,g (e w))≤∑i:I,g i:=by
  rw [rawTopNativeFiniteWindowImageSum432 e g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>h i)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFiniteWindowSplit432
