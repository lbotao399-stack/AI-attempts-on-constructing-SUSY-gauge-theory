import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Exact old fine secondary vector difference. The affine row
freezes ell at the copied field and differentiates the curvature;
the genuine true secondary row uses ell(U), not ell(Ubar).
Retain the complete original finite roster, split local and tail
without replacing it by an evaluated nonzero support. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

theorem actualOldNativeAnnularFineSecondaryFold432
    {I:Type}[Fintype I][DecidableEq I](E:Finset I)
    (ell ellbar F Fbar DF:I→ℝ)
    (A B C E0 T1 T2:ℝ)(hA:0≤A)(hB:0≤B)(hC:0≤C)(hE0:0≤E0)
    (hF:∀i∈E,|F i|≤A)
    (hErr:∀i∈E,|F i-Fbar i-DF i|≤E0)
    (hRow:∑i∈E,|ellbar i|≤B)
    (hDiff:∑i∈E,|ell i-ellbar i|≤C)
    (hTail1:∑i∈Finset.univ\E,|ell i*F i|≤T1)
    (hTail2:∑i∈Finset.univ\E,|ellbar i*(Fbar i+DF i)|≤T2):
    |(∑i,ell i*F i)-(∑i,ellbar i*(Fbar i+DF i))|≤B*E0+C*A+T1+T2:=by
  let R:=fun i=>ell i*F i-ellbar i*(Fbar i+DF i)
  have hR(i:I):R i=ellbar i*(F i-Fbar i-DF i)+(ell i-ellbar i)*F i:=by
    unfold R
    ring
  have hloc:∑i∈E,|R i|≤B*E0+C*A:=by
    calc
      _≤∑i∈E,(|ellbar i| *E0+|ell i-ellbar i| *A):=by
        apply Finset.sum_le_sum
        intro i hi
        rw [hR]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hErr i hi) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hF i hi) (abs_nonneg _))
      _=(∑i∈E,|ellbar i|)*E0+(∑i∈E,|ell i-ellbar i|)*A:=by
        rw [Finset.sum_add_distrib,Finset.sum_mul,Finset.sum_mul]
      _≤_:=add_le_add (mul_le_mul_of_nonneg_right hRow hE0) (mul_le_mul_of_nonneg_right hDiff hA)
  have htail:∑i∈Finset.univ\E,|R i|≤T1+T2:=by
    calc
      _≤∑i∈Finset.univ\E,(|ell i*F i|+|ellbar i*(Fbar i+DF i)|):=by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [R,sub_eq_add_neg,abs_neg] using
          (abs_add_le (ell i*F i) (-(ellbar i*(Fbar i+DF i))))
      _=(∑i∈Finset.univ\E,|ell i*F i|)+(∑i∈Finset.univ\E,|ellbar i*(Fbar i+DF i)|):=
        Finset.sum_add_distrib
      _≤_:=add_le_add hTail1 hTail2
  rw [←Finset.sum_sub_distrib]
  change |∑i,R i|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hdis:Disjoint E (Finset.univ\E):=Finset.disjoint_left.mpr (by intro i hi hj;exact (Finset.mem_sdiff.mp hj).2 hi)
  have hu:E∪(Finset.univ\E)=Finset.univ:=by
    ext i
    by_cases hi:i∈E <;> simp [hi]
  rw [←hu,Finset.sum_union hdis]
  linarith only [hloc,htail]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineSecondaryFold432
