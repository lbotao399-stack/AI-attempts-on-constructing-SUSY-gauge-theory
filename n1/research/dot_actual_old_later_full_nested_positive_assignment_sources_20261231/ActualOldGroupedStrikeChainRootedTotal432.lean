import ActualOldGroupedRootedRotorLocalPrice432
import ActualOldGroupedStrikePositiveChain432

/-! Whole endpoint-summed actual single-strike chain bound.
The left chain uses COLUMN sums, right uses ROW sums, and
the true one struck block has a TOTAL rooted mass from its
complete stored-link read. Hence even closed E2 trace summed
over all physical q has no free volume. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Total source/target sum, before signed chain coefficients.
This is stronger than the trace restriction. H,T unstruck
left prefix use column caps h,t; T and R right suffix use
row caps t,r; strike totals dh,dt,dr are true rooted costs. -/
theorem actualOldGroupedStrikeChain_total432
    (H T R Hd Td Rd:Site n→Site n→ℝ)(hH:∀x y,0≤H x y)(hT:∀x y,0≤T x y)
    (hR:∀x y,0≤R x y)(hHd:∀x y,0≤Hd x y)(hTd:∀x y,0≤Td x y)(hRd:∀x y,0≤Rd x y)
    (h t r dh dt dr:ℝ)(hh:0≤h)(ht:0<t)(hr:0≤r)(hdh:0≤dh)(hdt:0≤dt)(hdr:0≤dr)
    (Hcol:∀y,∑x,H x y≤h)(Tcol:∀y,∑x,T x y≤t)
    (Trow:∀x,∑y,T x y≤t)(Rrow:∀x,∑y,R x y≤r)
    (Hdtotal:∑x:Site n,∑y:Site n,Hd x y≤dh)
    (Tdtotal:∑x:Site n,∑y:Site n,Td x y≤dt)
    (Rdtotal:∑x:Site n,∑y:Site n,Rd x y≤dr)
    (j:ℕ):
    (∑x:Site n,∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedStrikeChainPrice432 H T R Hd Td Rd x y j mid)≤
      dh*t^j*r+h*(j:ℝ)*t^(j-1)*dt*r+h*t^j*dr:=by
  classical
  induction j generalizing H Hd h dh with
  | zero=>
    let e:(Fin 1→Site n)≃Site n:=Equiv.funUnique _ _
    simp_rw [←e.symm.sum_comp]
    simp [actualOldGroupedStrikeChainPrice432,e,Finset.sum_add_distrib,←Finset.mul_sum]
    have hA:(∑x:Site n,∑a:Site n,Hd x a*(∑y:Site n,R a y))≤dh*r:=by
      refine (Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun a _=>
        mul_le_mul_of_nonneg_left (Rrow a) (hHd _ _)).trans ?_
      simp_rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right Hdtotal hr
    have hB:(∑x:Site n,∑a:Site n,H x a*(∑y:Site n,Rd a y))≤h*dr:=by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
      refine (Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_right (Hcol a)
        (Finset.sum_nonneg fun y _=>hRd a y)).trans ?_
      simp_rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left Rdtotal hh
    exact add_le_add hA hB
  | succ j ih=>
    let e:=actualOldSiteSequenceHead432 (n:=n) (j+1)
    simp_rw [←e.symm.sum_comp,Fintype.sum_prod_type]
    simp only [e,actualOldSiteSequenceHead432,Equiv.coe_fn_symm_mk,
      actualOldGroupedStrikeChainPrice432,Fin.cons_zero,Fin.cons_succ,
      Finset.sum_add_distrib,←Finset.mul_sum]
    let P:=fun a:Site n=>∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedPositiveChainPrice432 T T R a y j mid
    let S:=fun a:Site n=>∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedStrikeChainPrice432 T T R Td Td Rd a y j mid
    have hP:∀a,P a≤t*t^j*r:=fun a=>actualOldGroupedPositiveChainPrice_row432 T T R
      hT hT hR t t r ht.le ht.le hr Trow Trow Rrow a j
    have hS:(∑a:Site n,S a)≤dt*t^j*r+t*(j:ℝ)*t^(j-1)*dt*r+t*t^j*dr:=
      ih T Td hT hTd t dt ht.le hdt Tcol Tdtotal
    have hSn:∀a,0≤S a:=fun a=>Finset.sum_nonneg fun mid _=>Finset.sum_nonneg fun y _=>
      actualOldGroupedStrikeChainPrice_nonneg432 T T R Td Td Rd hT hT hR hTd hTd hRd a y j mid
    have hA:(∑x:Site n,∑a:Site n,Hd x a*P a)≤dh*(t*t^j*r):=by
      refine (Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun a _=>
        mul_le_mul_of_nonneg_left (hP a) (hHd _ _)).trans ?_
      simp_rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right Hdtotal (by positivity)
    have hB:(∑x:Site n,∑a:Site n,H x a*S a)≤
      h*(dt*t^j*r+t*(j:ℝ)*t^(j-1)*dt*r+t*t^j*dr):=by
      rw [Finset.sum_comm]
      simp_rw [←Finset.sum_mul]
      refine (Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_right (Hcol a) (hSn a)).trans ?_
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hS hh
    refine (add_le_add hA hB).trans_eq ?_
    cases j with
    | zero=>simp <;> ring
    | succ j=>simp [pow_succ] <;> ring

end
end XuGap.ActualMicroscopicRowsU01
