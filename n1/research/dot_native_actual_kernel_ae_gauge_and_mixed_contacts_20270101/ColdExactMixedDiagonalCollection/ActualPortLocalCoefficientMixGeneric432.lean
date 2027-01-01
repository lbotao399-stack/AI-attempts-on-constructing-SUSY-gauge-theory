import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
namespace Paper
open Finset
open scoped BigOperators
theorem actualPortDiagonalColorSumGeneric432 {E A B C:Type*}[AddCommMonoid E]
    [Fintype A][Fintype B][Fintype C][DecidableEq C] (F:A→B→C→C→E):
    (∑a,∑b,∑c,F a b c c)=
      ∑ p:A×C,∑q:B×C,if p.2=q.2 then F p.1 q.1 p.2 q.2 else 0:=by
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _=∑c,∑b,F a b c c:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro b hb
      symm
      rw [Finset.sum_eq_single c]
      · simp
      · intro d hd hdc
        simp [Ne.symm hdc]
      · simp
theorem actualPortLocalCoefficientMixGeneric432 {E I P Q:Type*}
    [AddCommMonoid E][Module ℂ E][Fintype I][Fintype P][Fintype Q]
    (z:I→ℂ)(K:I→P→ℂ)(L:I→P→Q→ℂ)(a:P→E)(b:P→Q→E):
    (∑p,(∑i,z i*K i p) • a p)+(∑p,∑q,(∑i,z i*L i p q) • b p q)=
      ∑i,z i • ((∑p,K i p • a p)+∑p,∑q,L i p q • b p q):=by
  simp only [smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,Finset.sum_smul]
  congr 1
  · exact Finset.sum_comm
  · calc
      _=∑p,∑i,∑q,(z i*L i p q) • b p q:=by
        apply Finset.sum_congr rfl
        intro p hp
        exact Finset.sum_comm
      _=_:=Finset.sum_comm
end Paper
#print axioms Paper.actualPortDiagonalColorSumGeneric432
#print axioms Paper.actualPortLocalCoefficientMixGeneric432
