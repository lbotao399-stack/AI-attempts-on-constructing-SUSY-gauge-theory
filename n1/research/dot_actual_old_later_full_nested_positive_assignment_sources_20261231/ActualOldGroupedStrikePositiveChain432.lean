import ActualOldGroupedSignPositiveChain432
import ActualOldGroupedPhysicalDStrikeRead432

/-! One true physical rotor strike in complete grouped raw
H·(T^k)^j·T^r path. The derivative price is a nonnegative
sum over a SINGLE actual struck block position, with all
unstruck original blocks retaining their a_k price. Both
full site labels and original order are kept. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Price for exactly one derivative occurrence along a given
literal ordered site chain. First factor or recursive suffix;
no differentiation of positive absolute envelope. -/
def actualOldGroupedStrikeChainPrice432
    (H T R Hd Td Rd:Site n→Site n→ℝ)(x y:Site n):
    (j:ℕ)→(Fin (j+1)→Site n)→ℝ
  | 0,mid=>Hd x (mid 0)*R (mid 0) y+H x (mid 0)*Rd (mid 0) y
  | j+1,mid=>Hd x (mid 0)*
      actualOldGroupedPositiveChainPrice432 T T R (mid 0) y j (fun i=>mid i.succ)+
    H x (mid 0)*actualOldGroupedStrikeChainPrice432 T T R Td Td Rd
      (mid 0) y j (fun i=>mid i.succ)
termination_by j mid=>j

theorem actualOldGroupedStrikeChainPrice_nonneg432
    (H T R Hd Td Rd:Site n→Site n→ℝ)(hH:∀x y,0≤H x y)(hT:∀x y,0≤T x y)
    (hR:∀x y,0≤R x y)(hHd:∀x y,0≤Hd x y)(hTd:∀x y,0≤Td x y)(hRd:∀x y,0≤Rd x y)
    (x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):
    0≤actualOldGroupedStrikeChainPrice432 H T R Hd Td Rd x y j mid:=by
  induction j generalizing H Hd x with
  | zero=>simp only [actualOldGroupedStrikeChainPrice432];positivity
  | succ j ih=>
    simp only [actualOldGroupedStrikeChainPrice432]
    exact add_nonneg
      (mul_nonneg (hHd _ _) (actualOldGroupedPositiveChainPrice_nonneg432 T T R hT hT hR _ _ _ _))
      (mul_nonneg (hH _ _) (ih T Td hT hTd _ _))

/-- Exact finite true chain row cost with differentiated
H or one T or differentiated tail. The positive t>0 allows
the polynomial factor j to use t^{j−1}; at j=0 it is zero.
No number of all output sites enters the result. -/
theorem actualOldGroupedStrikeChainPrice_row432
    (H T R Hd Td Rd:Site n→Site n→ℝ)(hH:∀x y,0≤H x y)(hT:∀x y,0≤T x y)
    (hR:∀x y,0≤R x y)(hHd:∀x y,0≤Hd x y)(hTd:∀x y,0≤Td x y)(hRd:∀x y,0≤Rd x y)
    (h t r dh dt dr:ℝ)(hh:0≤h)(ht:0<t)(hr:0≤r)(hdh:0≤dh)(hdt:0≤dt)(hdr:0≤dr)
    (Hrow:∀x,∑y,H x y≤h)(Trow:∀x,∑y,T x y≤t)(Rrow:∀x,∑y,R x y≤r)
    (Hdrow:∀x,∑y,Hd x y≤dh)(Tdrow:∀x,∑y,Td x y≤dt)(Rdrow:∀x,∑y,Rd x y≤dr)
    (x:Site n)(j:ℕ):
    (∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedStrikeChainPrice432 H T R Hd Td Rd x y j mid)≤
      dh*t^j*r+h*(j:ℝ)*t^(j-1)*dt*r+h*t^j*dr:=by
  classical
  induction j generalizing H Hd h dh x with
  | zero=>
    let e:(Fin 1→Site n)≃Site n:=Equiv.funUnique _ _
    rw [←e.symm.sum_comp]
    simp [actualOldGroupedStrikeChainPrice432,e,Finset.sum_add_distrib,←Finset.mul_sum]
    exact add_le_add
      ((Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (Rrow a) (hHd _ _)).trans
        (by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (Hdrow x) hr))
      ((Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (Rdrow a) (hH _ _)).trans
        (by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (Hrow x) hdr))
  | succ j ih=>
    let e:=actualOldSiteSequenceHead432 (n:=n) (j+1)
    rw [←e.symm.sum_comp,Fintype.sum_prod_type]
    simp only [e,actualOldSiteSequenceHead432,Equiv.coe_fn_symm_mk,
      actualOldGroupedStrikeChainPrice432,Fin.cons_zero,Fin.cons_succ,
      Finset.sum_add_distrib,←Finset.mul_sum]
    have hA:∀a,∑mid:Fin (j+1)→Site n,∑y:Site n,
        actualOldGroupedPositiveChainPrice432 T T R a y j mid≤t*t^j*r:=
      fun a=>actualOldGroupedPositiveChainPrice_row432 T T R hT hT hR t t r
        ht.le ht.le hr Trow Trow Rrow a j
    have hB:∀a,∑mid:Fin (j+1)→Site n,∑y:Site n,
        actualOldGroupedStrikeChainPrice432 T T R Td Td Rd a y j mid≤
        dt*t^j*r+t*(j:ℝ)*t^(j-1)*dt*r+t*t^j*dr:=
      fun a=>ih T Td hT hTd t dt ht.le hdt Trow Tdrow a
    calc
      _≤∑a:Site n,Hd x a*(t*t^j*r)+
          ∑a:Site n,H x a*(dt*t^j*r+t*(j:ℝ)*t^(j-1)*dt*r+t*t^j*dr):=
        add_le_add
          (Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hA a) (hHd _ _))
          (Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_left (hB a) (hH _ _))
      _≤dh*(t*t^j*r)+h*(dt*t^j*r+t*(j:ℝ)*t^(j-1)*dt*r+t*t^j*dr):=by
        rw [←Finset.sum_mul,←Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (Hdrow x) (by positivity))
          (mul_le_mul_of_nonneg_right (Hrow x) (by positivity))
      _=_:=by
        cases j with
        | zero=>simp <;> ring
        | succ j=>simp [pow_succ] <;> ring

end
end XuGap.ActualMicroscopicRowsU01
