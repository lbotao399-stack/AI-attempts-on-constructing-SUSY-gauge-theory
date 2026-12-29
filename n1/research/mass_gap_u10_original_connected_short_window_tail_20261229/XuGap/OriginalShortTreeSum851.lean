import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
namespace XuGap.NativeSchwartz
open scoped BigOperators
/-- Elimination code of a chosen rooted spanning tree, with independent
branches joined only at their common vertex. The edge object is the
actual absolute (already weighted) line. Non-tree lines use their
actual sup bound at the corresponding configuration. -/
inductive OriginalShortTree851 (ι:Type)
| leaf
| fork (a b:OriginalShortTree851 ι)
| edge (K:ι→ι→ℝ)(B:ℝ)(a:OriginalShortTree851 ι)
variable {ι:Type} [Fintype ι]
def OriginalShortTree851.read : OriginalShortTree851 ι→ι→ℝ
| .leaf,_=>1
| .fork a b,x=>a.read x*b.read x
| .edge K _ a,x=>∑ y,K x y*a.read y
def OriginalShortTree851.budget : OriginalShortTree851 ι→ℝ
| .leaf=>1
| .fork a b=>a.budget*b.budget
| .edge _ B a=>B*a.budget
def OriginalShortTree851.good : OriginalShortTree851 ι→Prop
| .leaf=>True
| .fork a b=>a.good∧b.good
| .edge K B a=>0≤B∧(∀ x y,0≤K x y)∧(∀ x,∑ y,K x y≤B)∧a.good
/-- Exact finite row elimination, not a volume-dependent count of all
root positions. Every edge's absolute row norm supplies its cost. -/
theorem originalShortTreeRead851 (T:OriginalShortTree851 ι)(h:T.good):
    0≤T.budget∧∀ x,0≤T.read x∧T.read x≤T.budget:=by
  induction T with
  | leaf=>simp [OriginalShortTree851.good,OriginalShortTree851.read,OriginalShortTree851.budget]
  | fork a b ha hb=>
    have ah:=ha h.1
    have bh:=hb h.2
    refine ⟨mul_nonneg ah.1 bh.1,fun x=>⟨mul_nonneg (ah.2 x).1 (bh.2 x).1,?_⟩⟩
    exact mul_le_mul (ah.2 x).2 (bh.2 x).2 (bh.2 x).1 ah.1
  | edge K B a ih=>
    have ah:=ih h.2.2.2
    refine ⟨mul_nonneg h.1 ah.1,fun x=>⟨?_,?_⟩⟩
    · exact Finset.sum_nonneg (fun y _=>mul_nonneg (h.2.1 x y) (ah.2 y).1)
    · change (∑ y,K x y*a.read y)≤B*a.budget
      calc
        _≤∑ y,K x y*a.budget:=Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (ah.2 y).2 (h.2.1 x y))
        _=(∑ y,K x y)*a.budget:=by rw [Finset.sum_mul]
        _≤_:=mul_le_mul_of_nonneg_right (h.2.2.1 x) ah.1
#print axioms originalShortTreeRead851
end XuGap.NativeSchwartz
