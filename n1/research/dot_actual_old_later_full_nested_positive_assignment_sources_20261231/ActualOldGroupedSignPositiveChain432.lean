import ActualOldGroupedSignFiniteDegreeRebind432
import Mathlib.Analysis.SpecificLimits.Normed

/-! Positive actual complete OLD grouped raw path row theorem.
The price is on the same finite intermediate site labels
as the actual grouped Wilson sign, not on a signed full
matrix power or on arbitrary elementary color paths. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Common nonnegative H, complete grouped T^k and tail T^r
block prices. The actual geometric source provides their
row bounds using the true physical fixed cutoff hull. -/
def actualOldGroupedPositiveChainPrice432
    (H T R:Site n→Site n→ℝ)(x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):ℝ:=
  H x (mid 0)*
    (List.ofFn fun i:Fin j=>T (mid i.castSucc) (mid i.succ)).prod*
    R (mid (Fin.last j)) y

theorem actualOldGroupedPositiveChainPrice_cons432
    (H T R:Site n→Site n→ℝ)(x y a:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):
    actualOldGroupedPositiveChainPrice432 H T R x y (j+1) (Fin.cons a mid)=
      H x a*actualOldGroupedPositiveChainPrice432 T T R a y j mid:=by
  unfold actualOldGroupedPositiveChainPrice432
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.prod_cons]
  congr 1 <;> simp [mul_assoc]

theorem actualOldGroupedPositiveChainPrice_nonneg432
    (H T R:Site n→Site n→ℝ)(hH:∀x y,0≤H x y)(hT:∀x y,0≤T x y)(hR:∀x y,0≤R x y)
    (x y:Site n)(j:ℕ)(mid:Fin (j+1)→Site n):
    0≤actualOldGroupedPositiveChainPrice432 H T R x y j mid:=by
  unfold actualOldGroupedPositiveChainPrice432
  apply mul_nonneg
  · apply mul_nonneg (hH _ _)
    apply List.prod_nonneg
    intro v hv
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hv
    rw [←hi]
    exact hT _ _
  · exact hR _ _

/-- Actual finite full row sum at degree block count j.
The finite h,t,r budgets are row-sum not times volume.
Each grouped internal multiplication stays a whole block. -/
theorem actualOldGroupedPositiveChainPrice_row432
    (H T R:Site n→Site n→ℝ)(hH:∀x y,0≤H x y)(hT:∀x y,0≤T x y)(hR:∀x y,0≤R x y)
    (h t r:ℝ)(hh:0≤h)(ht:0≤t)(hr:0≤r)
    (Hrow:∀x,∑y,H x y≤h)(Trow:∀x,∑y,T x y≤t)(Rrow:∀x,∑y,R x y≤r)
    (x:Site n)(j:ℕ):
    (∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedPositiveChainPrice432 H T R x y j mid)≤h*t^j*r:=by
  classical
  induction j generalizing H h x with
  | zero=>
    let e:(Fin 1→Site n)≃Site n:=Equiv.funUnique _ _
    rw [←e.symm.sum_comp]
    simp [actualOldGroupedPositiveChainPrice432,e,←Finset.mul_sum]
    calc
      _≤∑a:Site n,H x a*r:=Finset.sum_le_sum fun a _=>
        mul_le_mul_of_nonneg_left (Rrow a) (hH _ _)
      _≤h*r:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (Hrow x) hr
  | succ j ih=>
    let e:=actualOldSiteSequenceHead432 (n:=n) (j+1)
    rw [←e.symm.sum_comp,Fintype.sum_prod_type]
    simp only [e,actualOldSiteSequenceHead432,Equiv.coe_fn_symm_mk,
      actualOldGroupedPositiveChainPrice_cons432,←Finset.mul_sum]
    calc
      _≤∑a:Site n,H x a*(t*t^j*r):=Finset.sum_le_sum fun a _=>
        mul_le_mul_of_nonneg_left (ih T hT t ht Trow a) (hH _ _)
      _≤h*(t*t^j*r):=by
        rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Hrow x) (by positivity)
      _=_:=by rw [pow_succ];ring

private theorem actualOldBlockProductPrice432
    (j:ℕ)(f:Fin j→OldColorSpinBlock)(g:Fin j→ℝ)(hg:∀i,‖f i‖≤g i):
    ‖(List.ofFn f).prod‖≤(List.ofFn g).prod:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [List.ofFn_succ,List.ofFn_succ,List.prod_cons,List.prod_cons]
    have ht:=ih (fun i=>f i.succ) (fun i=>g i.succ) (fun i=>hg i.succ)
    exact (norm_mul_le _ _).trans (mul_le_mul (hg 0) ht (norm_nonneg _)
      ((norm_nonneg _).trans (hg 0)))

/-- Actual literal grouped coefficient domination by full
block norm budgets. hPrice/tPrice/rPrice are genuine actual
common physical block envelopes supplied BEFORE all chart
absolute sums; the inequality uses c_m≤1 exactly once. -/
theorem actualOldGroupedSignPathCoeff_price432 {k:ℕ}
    (U:Config n)(x y:Site n)(d:ActualOldGroupedSignPath n k)
    (H T R:Site n→Site n→ℝ)
    (hH:∀a b,‖actualOldSiteBlock (wilsonH U) a b‖≤H a b)
    (hT:∀a b,‖actualOldGroupedTBlock k (actualOldGroupedCutoff k) U a b‖≤T a b)
    (hR:∀a b,‖actualOldSiteBlock ((slack (wilsonH U))^d.r.val) a b‖≤R a b):
    ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y d‖≤
      actualOldGroupedPositiveChainPrice432 H T R x y d.j d.mid:=by
  have h0:0≤H x (d.mid 0):=(norm_nonneg _).trans (hH _ _)
  have h1:0≤R (d.mid (Fin.last d.j)) y:=(norm_nonneg _).trans (hR _ _)
  let l:=List.ofFn (fun i:Fin d.j=>
      actualOldGroupedTBlock k (actualOldGroupedCutoff k) U (d.mid i.castSucc) (d.mid i.succ))
  let p:=List.ofFn (fun i:Fin d.j=>T (d.mid i.castSucc) (d.mid i.succ))
  have hProd:‖l.prod‖≤p.prod:=by
    exact actualOldBlockProductPrice432 _ _ _ (fun i=>hT _ _)
  have hc:‖(((signCoeff (actualOldGroupedSignPathDegree d):ℝ):ℂ)/16)‖≤1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (XuGap.ActualU1PolarityConvergenceU01.signCoeff_nonneg _)]
    norm_num
    have := XuGap.ActualU1PolarityConvergenceU01.signCoeff_le_one (actualOldGroupedSignPathDegree d)
    linarith
  unfold actualOldGroupedSignPathCoeff actualOldGroupedPositiveChainPrice432
  change ‖_ • (actualOldSiteBlock (wilsonH U) x (d.mid 0)*l.prod*
    actualOldSiteBlock ((slack (wilsonH U))^d.r.val) (d.mid (Fin.last d.j)) y)‖≤_
  rw [norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans ?_
  refine (norm_mul_le _ _).trans ?_
  refine mul_le_mul ?_ (hR _ _) (norm_nonneg _) (by positivity)
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hH _ _) hProd (norm_nonneg _) h0)

end
end XuGap.ActualMicroscopicRowsU01
