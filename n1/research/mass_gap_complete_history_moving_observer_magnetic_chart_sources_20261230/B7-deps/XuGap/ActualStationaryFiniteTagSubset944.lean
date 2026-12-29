import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Complex.Basic

/-! Raw finite tag marginal on an actual retained subset, conditional
on the earlier shared frame tuple. Every omitted reference branch
sums to one under its true conditional law. The retained observable
must depend only on the included tags; no signed gas factorization. -/
noncomputable section
namespace XuGap.ActualStationaryFiniteTagSubset944
open scoped BigOperators
variable {E B:Type*} [Fintype E] [DecidableEq E] [Fintype B]

theorem finite_tag_subset_marginal (p:E→Prop) [DecidablePred p]
    (q:E→B→ℂ) (hq:∀ e,∑ j,q e j=1)
    (f:({e:E//p e}→B)→ℂ):
    (∑ j:E→B,f (fun e=>j e)*(∏ e,q e (j e)))=
      ∑ j:({e:E//p e}→B),f j*(∏ e:{e:E//p e},q e (j e)):=by
  classical
  let e:=Equiv.piEquivPiSubtypeProd p (fun _=>B)
  have hsplit (j:E→B):
      (∏ k,q k (j k))=(∏ k:{k:E//p k},q k (j k))*
        (∏ k:{k:E//¬p k},q k (j k)):=
    (Fintype.prod_subtype_mul_prod_subtype p (fun k=>q k (j k))).symm
  have hu : (∑ z:({k:E//¬p k}→B),∏ k:{k:E//¬p k},q k (z k))=1:=by
    rw [←Fintype.prod_sum]
    simp_rw [hq,Finset.prod_const_one]
  calc
    _=(∑ z:({k:E//p k}→B)×({k:E//¬p k}→B),
        f z.1*((∏ k:{k:E//p k},q k (z.1 k))*(∏ k:{k:E//¬p k},q k (z.2 k)))):=by
      apply Fintype.sum_equiv e
      intro j
      rw [hsplit]
      rfl
    _=_:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Prod.fst,Prod.snd,←mul_assoc]
      rw [←Finset.mul_sum,hu,mul_one]

end XuGap.ActualStationaryFiniteTagSubset944
end
#print axioms XuGap.ActualStationaryFiniteTagSubset944.finite_tag_subset_marginal

