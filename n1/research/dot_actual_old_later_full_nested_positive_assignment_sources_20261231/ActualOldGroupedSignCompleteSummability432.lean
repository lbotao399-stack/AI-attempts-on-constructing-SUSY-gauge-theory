import ActualOldGroupedHTailGlobalPrice432
import ActualOldGroupedSignFullRead432
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! Complete positive actual old microscopic grouped path
summability, BEFORE native physical polar sign equality.
No Summable hypothesis on the individual grouped bank is
assumed when using the real global block caps. The strict
integer block size is selected once from original fixed q
and physical dimension, independent of U or period. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
open Filter
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldGroupedBudget432 (k:ℕ):ℝ:=
  (4*k+1:ℝ)^4*(Real.sqrt 48*(1023/1024:ℝ)^k)

theorem actualOldGroupedBudget_choose432:∃k:ℕ,0<k∧actualOldGroupedBudget432 k<1/4:=by
  have hPow:Tendsto (fun k:ℕ=>(k:ℝ)^4*(1023/1024:ℝ)^k) atTop (𝓝 0):=
    tendsto_pow_const_mul_const_pow_of_lt_one (by norm_num : 0≤(1023/1024:ℝ)) (by norm_num : (1023/1024:ℝ)<1) 4
  have hLimit:Tendsto (fun k:ℕ=>(7*5^4:ℝ)*((k:ℝ)^4*(1023/1024:ℝ)^k)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.mul hPow)
  have hSmall:=hLimit.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  obtain ⟨k,hk,hS⟩:=((eventually_gt_atTop (0:ℕ)).and hSmall).exists
  refine ⟨k,hk,lt_of_le_of_lt ?_ hS⟩
  unfold actualOldGroupedBudget432
  have hk1:1≤(k:ℝ):=by exact_mod_cast hk
  have hs:Real.sqrt 48≤7:=by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤48),Real.sqrt_nonneg 48]
  have hA:(4*k+1:ℝ)^4≤(5*(k:ℝ))^4:=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc
    _≤(5*(k:ℝ))^4*(7*(1023/1024:ℝ)^k):=by gcongr
    _=_:=by ring

def actualOldGroupedTailBudget432(k:ℕ):ℝ:=(4*k+1:ℝ)^4*(12*2^k)

/-- Same genuine countable label reordered so the outer
grouped count is j and inner finite remainder and sites.
This is a bijection, not averaging over another path. -/
def actualOldFullGroupedCountEquiv432 (k:ℕ):
    ActualOldFullGroupedDegreeLabel432 n k≃(Σ j:ℕ,Fin k×(Fin (j+1)→Site n)) where
  toFun d:=⟨d.1.1,d.1.2,d.2⟩
  invFun d:=⟨(d.1,d.2.1),d.2.2⟩
  left_inv d:=by rcases d with ⟨⟨j,r⟩,m⟩;rfl
  right_inv d:=by rcases d with ⟨j,r,m⟩;rfl

theorem actualOldFullGroupedCount_normSummable432
    (k:ℕ)(hk:actualOldGroupedBudget432 k<1)
    (U:Config n)(x y:Site n):
    Summable (fun d:Σj:ℕ,Fin k×(Fin (j+1)→Site n)=>
      ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (⟨d.1,d.2.1,d.2.2⟩:ActualOldGroupedSignPath n k)‖):=by
  classical
  let a:=actualOldGroupedBudget432 k
  let H:ℝ:=3^4*156
  let R:=actualOldGroupedTailBudget432 k
  have ha:0≤a:=by unfold a actualOldGroupedBudget432;positivity
  have hH:0≤H:=by positivity
  have hR:0≤R:=by unfold R actualOldGroupedTailBudget432;positivity
  have hOne:∀(j:ℕ)(r:Fin k),
      (∑mid:Fin (j+1)→Site n,
        ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
          (⟨j,r,mid⟩:ActualOldGroupedSignPath n k)‖)≤H*a^j*R:=by
    intro j r
    let hp:=actualOldHBlockPrice432 (n:=n)
    let tp:=actualOldGroupedTCutPrice432 (n:=n) k
    let rp:=actualOldTailBlockPrice432 (n:=n) r.val
    have hh:∀x y,0≤hp x y:=by intro x y;exact (norm_nonneg _).trans (actualOldHBlockPrice_bound432 U x y)
    have ht:∀x y,0≤tp x y:=by intro x y;exact (norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U x y)
    have hr:∀x y,0≤rp x y:=by intro x y;exact (norm_nonneg _).trans (actualOldTailBlockPrice_bound432 r.val U x y)
    have hTail:∀x,∑y,rp x y≤R:=by
      intro x
      refine (actualOldTailBlockPrice_row432 r.val x).trans ?_
      have hl:(r.val:ℝ)≤k:=by exact_mod_cast r.isLt.le
      unfold R actualOldGroupedTailBudget432
      gcongr
    calc
      _≤∑mid:Fin (j+1)→Site n,actualOldGroupedPositiveChainPrice432 hp tp rp x y j mid:=
        Finset.sum_le_sum fun mid _=>actualOldGroupedSignPathCoeff_price432 U x y
          ⟨j,r,mid⟩ hp tp rp (actualOldHBlockPrice_bound432 U)
          (actualOldGroupedTCutPrice_bound432 k U) (actualOldTailBlockPrice_bound432 r.val U)
      _≤∑mid:Fin (j+1)→Site n,∑y:Site n,
          actualOldGroupedPositiveChainPrice432 hp tp rp x y j mid:=
        Finset.sum_le_sum fun mid _=>Finset.single_le_sum
          (fun z _=>actualOldGroupedPositiveChainPrice_nonneg432 hp tp rp hh ht hr x z j mid)
          (Finset.mem_univ y)
      _≤_:=actualOldGroupedPositiveChainPrice_row432 hp tp rp hh ht hr H a R hH ha hR
        actualOldHBlockPrice_row432 (actualOldGroupedTCutPrice_row432 k) hTail x j
  apply (summable_sigma_of_nonneg (fun d=>norm_nonneg _)).2
  refine ⟨fun j=>summable_of_finite _,?_⟩
  simp only [tsum_fintype,Fintype.sum_prod_type]
  have hGeom:Summable (fun j:ℕ=>(k:ℝ)*H*R*a^j):=
    (summable_geometric_of_lt_one ha hk).mul_left _
  exact hGeom.of_nonneg_of_le (fun j=>Finset.sum_nonneg fun r _=>Finset.sum_nonneg fun m _=>norm_nonneg _)
    (fun j=>by
      calc
        _≤∑r:Fin k,H*a^j*R:=Finset.sum_le_sum fun r _=>hOne j r
        _=_:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

theorem actualOldFullGroupedDegree_summable432
    (k:ℕ)(hk:actualOldGroupedBudget432 k<1)
    (U:Config n)(x y:Site n):
    Summable (fun d:ActualOldFullGroupedDegreeLabel432 n k=>
      actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (actualOldFullGroupedDegreeDecode432 d)):=by
  apply Summable.of_norm
  exact (actualOldFullGroupedCountEquiv432 (n:=n) k).summable_iff.mpr
    (actualOldFullGroupedCount_normSummable432 k hk U x y)

end
end XuGap.ActualMicroscopicRowsU01
