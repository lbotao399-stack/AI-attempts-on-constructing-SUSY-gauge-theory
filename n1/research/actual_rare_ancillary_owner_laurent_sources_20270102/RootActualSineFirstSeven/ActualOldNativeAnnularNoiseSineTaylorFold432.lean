import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
/-- Exact old residual subtraction in one fixed physical proof gauge:
two actual sine-remainder errors, one linear sine-insertion error,
and one finite supported discrepancy of the original DQ columns from
their literal flat linear response. No global field cardinal factor. -/
theorem actualOldNativeAnnularNoiseSineTaylorFold432 {Q:Type}[Fintype Q]
    (E:Finset Q)(w d dFlat:Q→ℝ)(F0 F1 C0 C1 Lw:ℝ)
    (A0 A1 As Ad W:ℝ)(hA0:0≤A0)(hA1:0≤A1)(hAs:0≤As)(hAd:0≤Ad)(hW:0≤W)
    (h0:|F0-C0|≤A0)(h1:|F1-C1|≤A1)
    (hS:|C1-C0+Lw|≤As)
    (hL:Lw=∑q,w q*dFlat q)
    (hSupp:∀q,q∉E→d q=dFlat q)
    (hD:∀q∈E,|d q-dFlat q|≤Ad)
    (hw:∀q∈E,|w q|≤W):
    |F1-F0+∑q,w q*d q|≤A0+A1+As+(E.card:ℝ)*W*Ad:=by
  classical
  have hEq:(∑q,w q*d q)-Lw=∑q∈E,w q*(d q-dFlat q):=by
    rw [hL,←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    symm
    exact Finset.sum_subset (Finset.subset_univ E) (fun q _ hq=>by rw [hSupp q hq,sub_self,mul_zero])
  have hDsum:|(∑q,w q*d q)-Lw|≤(E.card:ℝ)*W*Ad:=by
    rw [hEq]
    calc
      _≤∑q∈E,|w q*(d q-dFlat q)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑q∈E,W*Ad:=Finset.sum_le_sum (fun q hq=>by
        rw [abs_mul]
        exact mul_le_mul (hw q hq) (hD q hq) (abs_nonneg _) hW)
      _=_:=by simp [nsmul_eq_mul];ring
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h0).1,(abs_le.mp h0).2,(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp hS).1,(abs_le.mp hS).2,(abs_le.mp hDsum).1,(abs_le.mp hDsum).2]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularNoiseSineTaylorFold432
