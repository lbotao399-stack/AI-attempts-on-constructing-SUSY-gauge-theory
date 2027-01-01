import ActualOldGroupedStrikeChainRootedTotal432

/-! Complete actual endpoint-summed positive physical rotor
derivative price. Rooted one-struck total prevents free volume
in the true closed E2 trace. The exact derivative coefficient
is the actual local source already proved, not a new Ddot. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldRootedHStrikeTotal432:ℝ:=(3^4:ℝ)^2*48

def actualOldRootedTStrikeTotal432(k:ℕ):ℝ:=
  ((4*k+1:ℝ)^4)^2*actualOldGroupedRotorTCutDerivativeCap432 k
    (actualOldGroupedCutoffM432 k)

def actualOldRootedRStrikeTotal432(k:ℕ):ℝ:=
  ((4*k+1:ℝ)^4)^2*(12*(k:ℝ)*2^k)

/-- The actual rooted full group price uses a true one stored
link derivative support at the chosen H/T/tail position. -/
def actualOldRootedRotorPrice432 {k:ℕ}(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(d:ActualOldFullGroupedDegreeLabel432 n k):ℝ:=
  actualOldGroupedRotorFullDerivativePrice432 U e a
    (actualOldGroupedRotorRootedLocalPrice432 k U e a) x y d

def actualOldRootedRotorDegreeBudget432(k j:ℕ):ℝ:=
  let h:ℝ:=3^4*156
  let t:=actualOldGroupedBudget432 k
  let r:=actualOldGroupedTailBudget432 k
  actualOldRootedHStrikeTotal432*t^j*r+
    h*(j:ℝ)*t^(j-1)*actualOldRootedTStrikeTotal432 k*r+
    h*t^j*actualOldRootedRStrikeTotal432 k

/-- All true physical x, y AND every actual intermediate site
label, at fixed j,r. A true single stored rotor localizes the
struck block, not only endpoint difference. -/
theorem actualOldRootedRotorDegreeTotal432 {k:ℕ}(hk:0<k)
    (U:Config n)(e:Link n)(a:Fin 3)(j:ℕ)(q:Fin k):
    (∑x:Site n,∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldRootedRotorPrice432 U e a x y ⟨(j,q),mid⟩)≤
      actualOldRootedRotorDegreeBudget432 k j:=by
  classical
  let h:ℝ:=3^4*156
  let t:=actualOldGroupedBudget432 k
  let r:=actualOldGroupedTailBudget432 k
  let P:=actualOldGroupedRotorRootedLocalPrice432 k U e a
  have ht:0<t:=by unfold t actualOldGroupedBudget432;positivity
  have hM:0≤actualOldGroupedCutoffM432 k:=(actualOldGroupedCutoffM_spec432 k).1
  have hH:∀x y,0≤actualOldHBlockPrice432 x y:=fun x y=>
    (norm_nonneg _).trans (actualOldHBlockPrice_bound432 U x y)
  have hT:∀x y,0≤actualOldGroupedTCutPrice432 k x y:=fun x y=>
    (norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U x y)
  have hR:∀x y,0≤actualOldTailBlockPrice432 q.val x y:=fun x y=>
    (norm_nonneg _).trans (actualOldTailBlockPrice_bound432 q.val U x y)
  have hdH:∀x y,0≤P.Hprice x y:=fun x y=>(norm_nonneg _).trans (P.Hbound x y 0)
  have hdT:∀x y,0≤P.Tprice x y:=fun x y=>(norm_nonneg _).trans (P.Tbound x y 0)
  have hdR:∀x y,0≤P.Rprice q x y:=fun x y=>(norm_nonneg _).trans (P.Rbound q x y 0)
  have hHcol:∀y:Site n,∑x:Site n,actualOldHBlockPrice432 x y≤h:=by
    intro y
    exact actualOldRawGroupedBallPrice_col432 1 156 (by norm_num) y
  have hTcol:∀y:Site n,∑x:Site n,actualOldGroupedTCutPrice432 k x y≤t:=by
    intro y
    have hh:=actualOldRawGroupedBallPrice_col432 (2*k) (Real.sqrt 48*(1023/1024:ℝ)^k)
      (by positivity) y
    convert hh using 1 <;> unfold t actualOldGroupedBudget432 <;> push_cast <;> ring
  have hRrow:∀x:Site n,∑y:Site n,actualOldTailBlockPrice432 q.val x y≤r:=by
    intro x
    refine (actualOldTailBlockPrice_row432 q.val x).trans ?_
    have hl:(q.val:ℝ)≤k:=by exact_mod_cast q.isLt.le
    unfold r actualOldGroupedTailBudget432
    gcongr
  have hHd:∑x:Site n,∑y:Site n,P.Hprice x y≤actualOldRootedHStrikeTotal432:=by
    exact actualOldRootedDerivativeBlockPrice_total432 1 48 (by norm_num) e
  have hTd:∑x:Site n,∑y:Site n,P.Tprice x y≤actualOldRootedTStrikeTotal432 k:=by
    have hh:=actualOldRootedDerivativeBlockPrice_total432 (2*k)
      (actualOldGroupedRotorTCutDerivativeCap432 k (actualOldGroupedCutoffM432 k))
      (by unfold actualOldGroupedRotorTCutDerivativeCap432;positivity) e
    convert hh using 1 <;> unfold actualOldRootedTStrikeTotal432 <;> push_cast <;> ring
  have hRd:∑x:Site n,∑y:Site n,P.Rprice q x y≤actualOldRootedRStrikeTotal432 k:=by
    refine (actualOldRootedDerivativeBlockPrice_total432 (2*q.val)
      (12*(q.val:ℝ)*2^q.val) (by positivity) e).trans ?_
    have hl:(q.val:ℝ)≤k:=by exact_mod_cast q.isLt.le
    unfold actualOldRootedRStrikeTotal432
    push_cast
    gcongr
  exact actualOldGroupedStrikeChain_total432 _ _ _ _ _ _ hH hT hR hdH hdT hdR
    h t r actualOldRootedHStrikeTotal432 (actualOldRootedTStrikeTotal432 k)
    (actualOldRootedRStrikeTotal432 k)
    (by positivity) ht (by positivity)
    (by unfold actualOldRootedHStrikeTotal432;positivity)
    (by unfold actualOldRootedTStrikeTotal432 actualOldGroupedRotorTCutDerivativeCap432;positivity)
    (by unfold actualOldRootedRStrikeTotal432;positivity)
    hHcol hTcol (actualOldGroupedTCutPrice_row432 k) hRrow hHd hTd hRd j

/-- Complete rooted degree budget summable for fixed k, before
any sign, trace, or endpoint cancellation. -/
theorem actualOldRootedRotorDegreeBudget_summable432(k:ℕ)(hk:0<k)
    (hBudget:actualOldGroupedBudget432 k<1):
    Summable (actualOldRootedRotorDegreeBudget432 k):=by
  let h:ℝ:=3^4*156
  let t:=actualOldGroupedBudget432 k
  let r:=actualOldGroupedTailBudget432 k
  have ht:0<t:=by unfold t actualOldGroupedBudget432;positivity
  have hg:Summable (fun j:ℕ=>t^j):=summable_geometric_of_lt_one ht.le hBudget
  have hj:Summable (fun j:ℕ=>(j:ℝ)*t^j):=
    summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa [Real.norm_eq_abs,abs_of_pos ht] using hBudget)
  have hm:∀j:ℕ,(j:ℝ)*t^(j-1)=(1/t)*((j:ℝ)*t^j):=by
    intro j
    cases j with
    | zero=>simp
    | succ j=>simp [pow_succ,ht.ne'] <;> field_simp
  change Summable (fun j:ℕ=>actualOldRootedHStrikeTotal432*t^j*r+
    h*(j:ℝ)*t^(j-1)*actualOldRootedTStrikeTotal432 k*r+
    h*t^j*actualOldRootedRStrikeTotal432 k)
  simp_rw [←mul_assoc h,hm]
  exact (((hg.mul_left actualOldRootedHStrikeTotal432).mul_right r).add
      ((((hj.mul_left (1/t)).mul_left h).mul_right (actualOldRootedTStrikeTotal432 k)).mul_right r)).add
      ((hg.mul_left h).mul_right (actualOldRootedRStrikeTotal432 k))

/-- Actual endpoint-summed trace bound through an arbitrary
finite grouped-degree truncation. All spin/color diagonals
can be charged by one factor 12 using their actual entry
bound. This sum is bounded uniformly by the summable degree
budget, independent of physical volume. -/
theorem actualOldRootedRotorCompleteFiniteTotal432 {k:ℕ}(hk:0<k)
    (U:Config n)(e:Link n)(a:Fin 3)(J:ℕ):
    (∑j∈Finset.range (J+1),∑q:Fin k,
      ∑x:Site n,∑mid:Fin (j+1)→Site n,∑y:Site n,
        actualOldRootedRotorPrice432 U e a x y ⟨(j,q),mid⟩)≤
      (k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    _≤∑q:Fin k,actualOldRootedRotorDegreeBudget432 k j:=
      Finset.sum_le_sum fun q _=>actualOldRootedRotorDegreeTotal432 hk U e a j q
    _=_:=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Direct actual scalar path derivative is bounded by this
root-localized price, not the original spatially uniform
row-only majorant. All real fields, admitted physical equality
proved in the separate original local Ddot source. -/
theorem actualOldRootedRotorDStrikeBound432 {k:ℕ}(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(i j:OldFermionFiber)(d:ActualOldFullGroupedDegreeLabel432 n k):
    ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y
        (actualOldFullGroupedDegreeDecode432 d) i j‖≤
      actualOldRootedRotorPrice432 U e a x y d:=by
  unfold actualOldGroupedDPathStrike
  change ‖(-1/2:ℂ)*deriv (actualOldGroupedRotorEntry432 U e a x y i j d) 0‖≤_
  rw [norm_mul,show ‖(-1/2:ℂ)‖=1/2 by norm_num]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    (actualOldGroupedRotorFullDerivative_bound432 U e a
      (actualOldGroupedRotorRootedLocalPrice432 k U e a) x y i j d 0).2

theorem actualOldRootedRotorPrice_nonneg432 {k:ℕ}(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(d:ActualOldFullGroupedDegreeLabel432 n k):
    0≤actualOldRootedRotorPrice432 U e a x y d:=by
  let P:=actualOldGroupedRotorRootedLocalPrice432 k U e a
  exact actualOldGroupedStrikeChainPrice_nonneg432 _ _ _ _ _ _
    (fun x y=>(norm_nonneg _).trans (actualOldHBlockPrice_bound432 U x y))
    (fun x y=>(norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U x y))
    (fun x y=>(norm_nonneg _).trans (actualOldTailBlockPrice_bound432 d.1.2.val U x y))
    (fun x y=>(norm_nonneg _).trans (P.Hbound x y 0))
    (fun x y=>(norm_nonneg _).trans (P.Tbound x y 0))
    (fun x y=>(norm_nonneg _).trans (P.Rbound d.1.2 x y 0)) x y d.1.1 d.2

/-- The closed microscopic E2 trace coefficient really sums
all physical original q=(site,spin,color). Root localization
above bounds its full positive one-rotor sum uniformly in
period; the actual trace has only its twelve true fiber
diagonals, not another independent volume count. -/
theorem actualOldRootedRotorTraceFiniteTotal432 {k:ℕ}(hk:0<k)
    (U:Config n)(e:Link n)(a:Fin 3)(J:ℕ):
    (∑j∈Finset.range (J+1),∑q:Fin k,
      ∑x:Site n,∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
        ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x x
          (actualOldFullGroupedDegreeDecode432 ⟨(j,q),mid⟩) i i‖)≤
      12*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  have hOne:∀j:ℕ,∀q:Fin k,∀x:Site n,∀mid:Fin (j+1)→Site n,
    (∑i:OldFermionFiber,‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x x
        (actualOldFullGroupedDegreeDecode432 ⟨(j,q),mid⟩) i i‖)≤
      12*(∑y:Site n,actualOldRootedRotorPrice432 U e a x y ⟨(j,q),mid⟩):=by
    intro j q x mid
    calc
      _≤∑i:OldFermionFiber,actualOldRootedRotorPrice432 U e a x x ⟨(j,q),mid⟩:=
        Finset.sum_le_sum fun i _=>actualOldRootedRotorDStrikeBound432 U e a x x i i ⟨(j,q),mid⟩
      _=12*actualOldRootedRotorPrice432 U e a x x ⟨(j,q),mid⟩:=by
        simp [Finset.sum_const,OldFermionFiber,nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun y _=>actualOldRootedRotorPrice_nonneg432 U e a x y ⟨(j,q),mid⟩)
          (Finset.mem_univ x)) (by norm_num)
  calc
    _≤∑j∈Finset.range (J+1),∑q:Fin k,
      ∑x:Site n,∑mid:Fin (j+1)→Site n,
        12*(∑y:Site n,actualOldRootedRotorPrice432 U e a x y ⟨(j,q),mid⟩):=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun q _=>
        Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun mid _=>hOne j q x mid
    _≤_ := by
      -- move the single fixed fiber multiplicity outside every
      -- actual finite path sum, then apply its actual bound.
      simp_rw [←Finset.mul_sum]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
          (actualOldRootedRotorCompleteFiniteTotal432 hk U e a J) (by norm_num)

end
end XuGap.ActualMicroscopicRowsU01
